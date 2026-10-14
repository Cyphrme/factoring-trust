import Log.Indexed
import Log.Window

/-!
# Log.Boundary — the boundary theorem

**Rank: structures (3), the log; the certificate side.** It reads
`Log.Indexed` and `Log.Window`, and contributes the boundary theorem
(`representation`, a theorem): what a bounded recombining verifier can
answer is a finalized window-local homomorphism. `sound_unsatisfiable`, a
theorem, shows the shape of `Sound` is needed, and `id_unitNonOverRevealing`
is a realization of its finalizer condition.

A bounded verifier answers an arbitrary window `[a, c)` from summaries of
blocks that tile it, recombined through a monoid. The boundary theorem says
what such a scheme can answer: any sound, complete, non-over-revealing
scheme of that shape answers a query that is a finalized window-local
homomorphism (`representation`), hence, by
`Log.Indexed.isLocalHom_iff_fold`, a finalized fold over indexed entries. Recombination is **definitional** in the scheme
shape below, not a hypothesis on an arbitrary verifier, and the
over-revealing condition (`NonOverRevealing`) is a **named property** of
schemes, used exactly where the proof needs it.

## The scheme shape

A certificate is a list of opened blocks, each an offset/length block
paired with a summary (`Cert`), and acceptance (`Verify`) is defined to be a
tiling of the window whose blocks all open, recombined through the monoid
(`recombine`, a fold of the opened summaries) and finalized. The finalizer
reads the window it answers as well as the summary: the empty window's
summary is the monoid's unit wherever the window sits, and its answer need
not be. A scheme whose acceptance has another shape, such as a succinct
argument checked against the root (J. Kilian, STOC 1992; S. Micali, SIAM
J. Comput. 2000), is outside the theorem, and nothing here constrains it.

`Sound` takes `a ≤ b` and `b ≤ w.length` as hypotheses rather than asking
its conclusion to manufacture them; `sound_unsatisfiable` is why: that shape
holds for no scheme at all, the empty certificate accepting `[a, a)` for
every `a` regardless of `w.length`.

## The extraction

Under `Sound` and `Complete`, against an externally given query `q` that is
window-local (`QueryLocal`, what "a window query" means), and
`NonOverRevealing` — two realized summaries of the same window the finalizer
cannot tell apart are the same summary — `representation` extracts a
summary from `q` alone (via `Classical.choose` over completeness) and shows
it is a window-local homomorphism whose finalization is `q`. Only
width-one window-locality is established from `NonOverRevealing`;
`IsLocalHom.of_localAtOne` supplies the rest.

When the query reads only its window's contents, wherever the window sits,
it is a finalized fold over raw entries (`representation_flat`), once the
finalizer also tells apart the summaries of one-entry windows at different
positions (`UnitNonOverRevealing`): the same-window `NonOverRevealing` never
compares a one-entry window at one position with one at another, which is
what makes the extracted measure blind to the index.
-/

namespace Log.Boundary

open Factoring Log
open Log.Window (Block Consecutive consecutive_append)
open Log.Indexed

variable {Entry Comm Val M : Type}

/-! ## The scheme shape -/

/-- A certificate: a list of opened blocks, each paired with its summary. -/
abbrev Cert (M : Type) := List (Block × M)

/-- The lengths of a certificate's blocks, summed. -/
def sumLen (c : Cert M) : Nat := (c.map (fun p => p.1.2)).sum

theorem sumLen_append (c1 c2 : Cert M) : sumLen (c1 ++ c2) = sumLen c1 + sumLen c2 := by
  unfold sumLen; rw [List.map_append, List.sum_append]

theorem sumLen_eq (c : Cert M) : sumLen c = ((c.map Prod.fst).map Prod.snd).sum := by
  unfold sumLen; rw [List.map_map]; rfl

/-- Recombine a certificate: the fold of its opened summaries, in order. -/
def recombine (Γm : FoldMonoid M) (c : Cert M) : M := foldAll Γm Prod.snd c

theorem recombine_cons (Γm : FoldMonoid M) (p : Block × M) (c : Cert M) :
    recombine Γm (p :: c) = Γm.op p.2 (recombine Γm c) := by
  show foldAll Γm Prod.snd ([p] ++ c) = _
  rw [foldAll_append, foldAll_singleton]
  rfl

/-- **The verifier, recombination definitional.** Acceptance of a
    certificate for `[a, b)` is a tiling of the window whose blocks all open
    against the commitment, recombined through `Γm`, and finalized. -/
def Verify (Γm : FoldMonoid M) (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
    (h : Comm) (a b : Nat) (c : Cert M) (v : Val) : Prop :=
  Consecutive (c.map Prod.fst) a ∧ a + sumLen c = b ∧ (∀ p ∈ c, Op h p.1 p.2) ∧
    finalize a b (recombine Γm c) = v

/-- **A window query.** Window-local, by definition of what a window query
    *is*, not a hypothesis the extraction adds. -/
def QueryLocal (q : Summary Val Entry) : Prop :=
  ∀ (a b : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length) (hb' : b ≤ w'.length),
    slice w a b = slice w' a b → q a b w hab hb = q a b w' hab hb'

/-- **Soundness**, scoped to windows that lie inside the record: `hab`/`hb`
    are hypotheses the caller supplies, not an existential the conclusion
    must produce (`sound_unsatisfiable`). -/
def Sound (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
    (q : Summary Val Entry) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) (c : Cert M) (v : Val),
    Verify Γm Op finalize (Γ.C w) a b c v → v = q a b w hab hb

/-- **The shape that does not work: asking the conclusion to manufacture
    `a ≤ b` and `b ≤ w.length` is unsatisfiable by every scheme.** The empty
    certificate `[]` verifies `[1, 1)` against the empty record's commitment,
    with no block to open, and no proof of `1 ≤ 0` exists for the conclusion
    to produce. The refutation never inspects `Op`, `finalize` or `q`. So
    `Sound` takes the bounds as hypotheses: this shows that form is needed,
    and is the argument the hypothesis registry cites for it. -/
theorem sound_unsatisfiable (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
    (q : Summary Val Entry) :
    ¬ (∀ (w : Record Entry) (a b : Nat) (c : Cert M) (v : Val),
        Verify Γm Op finalize (Γ.C w) a b c v →
          ∃ (hab : a ≤ b) (hb : b ≤ w.length), v = q a b w hab hb) := by
  intro hsound
  have hv : Verify Γm Op finalize (Γ.C ([] : Record Entry)) 1 1 [] (finalize 1 1 Γm.e) :=
    ⟨trivial, rfl, fun p hp => by simp at hp, rfl⟩
  obtain ⟨_, hb, _⟩ := hsound [] 1 1 [] (finalize 1 1 Γm.e) hv
  simp at hb

/-- **Completeness**, over arbitrary windows: every window the record has
    has an accepting certificate for the query's own value. -/
def Complete (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
    (q : Summary Val Entry) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
    ∃ c : Cert M, Verify Γm Op finalize (Γ.C w) a b c (q a b w hab hb)

/-- A summary of `[a, b)` that arises as *some* accepted tiling's
    recombination, over *some* record: the raw material `NonOverRevealing`
    compares. -/
def Realized (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (a b : Nat) (m : M) : Prop :=
  ∃ (w : Record Entry) (c : Cert M), Consecutive (c.map Prod.fst) a ∧ a + sumLen c = b ∧
    (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧ recombine Γm c = m

/-- **The named property (the over-revealing condition).** The verifier's
    decision is exactly what its summaries are: two realized summaries of
    the *same* window that the finalizer cannot distinguish really are the
    same summary. A scheme whose finalizer hides genuine structure the
    verifier compares fails this, and is excluded. -/
def NonOverRevealing (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val) : Prop :=
  ∀ (a b : Nat) (m m' : M), Realized Γm Γ Op a b m → Realized Γm Γ Op a b m' →
    finalize a b m = finalize a b m' → m = m'

/-- A finalizer injective at every window is non-over-revealing outright —
    the `Realized` restriction is slack it never needs. This is the case of
    a verifier that compares the summaries themselves (the compact range's
    peak list, `Log.Consistency.compactFinalize`). -/
theorem nonOverRevealing_of_injective (Γm : FoldMonoid M)
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (Op : Comm → Block → M → Prop)
    (finalize : Nat → Nat → M → Val)
    (hinj : ∀ (a b : Nat) (m m' : M), finalize a b m = finalize a b m' → m = m') :
    NonOverRevealing Γm Γ Op finalize :=
  fun a b m m' _ _ h => hinj a b m m' h

/-! ## The extraction -/

section Extraction

variable (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
variable (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
variable (q : Summary Val Entry)

/-- **The extracted summary.** `h a b w` is *some* accepted certificate's
    recombined value for `[a, b)` of `w`: completeness supplies one, and
    `Classical.choose` picks it; `NonOverRevealing` is what makes the choice
    not matter. -/
noncomputable def h (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) : M :=
  recombine Γm (Classical.choose (hcomp w a b hab hb))

/-- **`h`'s own certificate**, over the *same* record `w` its argument
    names: the fact `h_empty`/`h_split` build on. -/
theorem h_spec (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    ∃ c : Cert M, Consecutive (c.map Prod.fst) a ∧ a + sumLen c = b ∧
      (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧ recombine Γm c = h Γm Γ Op finalize q hcomp a b w hab hb :=
  have hV := Classical.choose_spec (hcomp w a b hab hb)
  ⟨Classical.choose (hcomp w a b hab hb), hV.1, hV.2.1, hV.2.2.1, rfl⟩

theorem h_realized (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    Realized Γm Γ Op a b (h Γm Γ Op finalize q hcomp a b w hab hb) := by
  obtain ⟨c, hcons, heq, hopen, hval⟩ := h_spec Γm Γ Op finalize q hcomp a b w hab hb
  exact ⟨w, c, hcons, heq, hopen, hval⟩

theorem h_finalize (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    finalize a b (h Γm Γ Op finalize q hcomp a b w hab hb) = q a b w hab hb :=
  (Classical.choose_spec (hcomp w a b hab hb)).2.2.2

/-- The empty window's certificate `[]`: accepted at any window `[a, a)` of
    any commitment, recombining to the unit. Combined with `Sound`, this is
    soundness alone forcing `finalize a a Γm.e = q a a w`. -/
theorem verify_nil (a : Nat) (w : Record Entry) :
    Verify Γm Op finalize (Γ.C w) a a [] (finalize a a Γm.e) :=
  ⟨trivial, rfl, fun p hp => by simp at hp, rfl⟩

theorem e_realized (a : Nat) (w : Record Entry) : Realized Γm Γ Op a a Γm.e :=
  ⟨w, [], trivial, rfl, fun p hp => by simp at hp, rfl⟩

/-- **The empty law.** Soundness at the `[]` certificate gives
    `finalize a a Γm.e = q a a w`; `h`'s own certificate gives the same
    equation for `h`'s value; `NonOverRevealing` (both are `Realized`)
    identifies the two. -/
theorem h_empty (hsound : Sound Γm Γ Op finalize q) (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (a : Nat) (w : Record Entry)
    (ha : a ≤ w.length) : h Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha = Γm.e := by
  have hnil := hsound w a a (Nat.le_refl a) ha [] (finalize a a Γm.e)
    (verify_nil Γm Γ Op finalize a w)
  have hhq := h_finalize Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha
  exact (hfaithful a a _ _ (e_realized Γm Γ Op a w)
    (h_realized Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha) (hnil.trans hhq.symm)).symm

/-- **The split law.** Concatenating the two certificates `h_spec` supplies
    for `[a, b)` and `[b, c)` of the *same* `w` gives an accepted
    certificate for `[a, c)` recombining to `op` of the two
    (`foldAll_append`); soundness identifies its finalized value with
    `q a c w`, and `NonOverRevealing` identifies the summary with `h`'s own
    at `[a, c)`. -/
theorem h_split (hsound : Sound Γm Γ Op finalize q) (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (a b c : Nat) (w : Record Entry)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    h Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc
      = Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
          (h Γm Γ Op finalize q hcomp b c w hbc hc) := by
  obtain ⟨c1, hcons1, heq1, hopen1, hval1⟩ :=
    h_spec Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc)
  obtain ⟨c2, hcons2, heq2, hopen2, hval2⟩ := h_spec Γm Γ Op finalize q hcomp b c w hbc hc
  have hconsApp : Consecutive ((c1 ++ c2).map Prod.fst) a := by
    rw [List.map_append]
    exact consecutive_append _ _ a hcons1 (by rw [← sumLen_eq, heq1]; exact hcons2)
  have heqApp : a + sumLen (c1 ++ c2) = c := by rw [sumLen_append]; omega
  have hopenApp : ∀ p ∈ c1 ++ c2, Op (Γ.C w) p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp' | hp'
    · exact hopen1 p hp'
    · exact hopen2 p hp'
  have hrec : recombine Γm (c1 ++ c2)
      = Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
          (h Γm Γ Op finalize q hcomp b c w hbc hc) := by
    rw [recombine, foldAll_append, ← recombine, ← recombine, hval1, hval2]
  have hqeq := hsound w a c (Nat.le_trans hab hbc) hc (c1 ++ c2) _
    ⟨hconsApp, heqApp, hopenApp, by rw [hrec]⟩
  have hhq := h_finalize Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc
  exact hfaithful a c _ _ (h_realized Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc)
    ⟨w, c1 ++ c2, hconsApp, heqApp, hopenApp, hrec⟩ (hhq.trans hqeq.symm)

/-- **Width-one window-locality.** Two records agreeing on `w[i]` both
    finalize `h`'s value at `[i, i+1)` to `q`'s own, the same value by `q`'s
    window-locality, so `NonOverRevealing` identifies the two summaries, across two
    different records. Needs no `Sound`. -/
theorem h_localAtOne (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (hloc : QueryLocal q) :
    LocalAtOne (h Γm Γ Op finalize q hcomp) := by
  intro i w w' hw hw' he
  have hqeq : q i (i + 1) w (Nat.le_succ i) hw = q i (i + 1) w' (Nat.le_succ i) hw' :=
    hloc i (i + 1) w w' (Nat.le_succ i) hw hw' (by rw [slice_one w hw, slice_one w' hw', he])
  have h1 := h_finalize Γm Γ Op finalize q hcomp i (i + 1) w (Nat.le_succ i) hw
  have h2 := h_finalize Γm Γ Op finalize q hcomp i (i + 1) w' (Nat.le_succ i) hw'
  exact hfaithful i (i + 1) _ _ (h_realized Γm Γ Op finalize q hcomp i (i + 1) w (Nat.le_succ i) hw)
    (h_realized Γm Γ Op finalize q hcomp i (i + 1) w' (Nat.le_succ i) hw')
    (h1.trans (hqeq.trans h2.symm))

/-- **`h` is a window-local homomorphism.** Only width-one window-locality
    is established (`h_localAtOne`); `IsLocalHom.of_localAtOne` derives the rest. -/
theorem h_isLocalHom (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    IsLocalHom Γm (h Γm Γ Op finalize q hcomp) :=
  IsLocalHom.of_localAtOne Γm _
    (h_empty Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_split Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_localAtOne Γm Γ Op finalize q hcomp hfaithful hloc)

/-- **The boundary theorem.** From any scheme of this shape — a query,
    sound and complete over arbitrary windows against certificates whose
    acceptance is definitionally a recombination, and not over-revealing —
    the summaries (`h`) form a window-local homomorphism, and the query is its
    finalization. -/
theorem representation (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    ∃ hh : Summary M Entry, IsLocalHom Γm hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        q a b w hab hb = finalize a b (hh a b w hab hb) :=
  ⟨h Γm Γ Op finalize q hcomp, h_isLocalHom Γm Γ Op finalize q hloc hsound hcomp hfaithful,
    fun w a b hab hb => (h_finalize Γm Γ Op finalize q hcomp a b w hab hb).symm⟩

end Extraction

/-! ## The boundary at raw entries

When the query reads only its window's contents, wherever the window sits
(`hblind`), and the finalizer tells apart the summaries of one-entry
windows at any two positions (`UnitNonOverRevealing`), the extracted
measure is blind to the index, and the query is a finalized fold over raw
entries (`representation_flat`). The same-window `NonOverRevealing` does not
suffice alone: it never compares a one-entry window at position `i` with one
at position `0`. Some such comparison is needed, since the conclusion fixes
the scheme's own monoid and finalizer: summaries that carry positions the
finalizer discards need not be a fold over raw entries in that monoid. -/

/-- **Non-over-revealing across one-entry windows.** Two realized summaries
    of one-entry windows, at any two positions, that the finalizer cannot
    tell apart are the same summary. -/
def UnitNonOverRevealing (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val) : Prop :=
  ∀ (i j : Nat) (m m' : M), Realized Γm Γ Op i (i + 1) m → Realized Γm Γ Op j (j + 1) m' →
    finalize i (i + 1) m = finalize j (j + 1) m' → m = m'

/-- **Satisfiable at any monoid and opener**: the identity finalizer
    discards nothing, so it tells apart one-entry summaries wherever they
    differ, regardless of `Γm`, `Γ` or `Op`. -/
theorem id_unitNonOverRevealing (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) : UnitNonOverRevealing Γm Γ Op (Val := M) (fun _ _ m => m) :=
  fun _ _ _ _ _ _ h => h

/-- **The boundary theorem at raw entries.** A scheme of the boundary
    theorem's shape whose query reads only its window's contents (`hblind`),
    not over-revealing, and whose finalizer tells apart the summaries of
    one-entry windows at any two positions, has a query that is a finalized
    fold over raw entries. The measure is the extracted summary of a
    one-entry record. -/
theorem representation_flat (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
    (q : Summary Val Entry)
    (hblind : ∀ (a b a' b' : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length)
      (hab' : a' ≤ b') (hb' : b' ≤ w'.length), slice w a b = slice w' a' b' →
        q a b w hab hb = q a' b' w' hab' hb')
    (hsound : Sound Γm Γ Op finalize q) (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize)
    (hunit : UnitNonOverRevealing Γm Γ Op finalize) :
    ∃ μ' : Entry → M, ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
      q a b w hab hb = finalize a b (rangeFold Γm μ' w a b) := by
  have hloc : QueryLocal q := fun a b w w' hab hb hb' hs => hblind a b a b w w' hab hb hab hb' hs
  let hh := h Γm Γ Op finalize q hcomp
  have hhom : IsLocalHom Γm hh := h_isLocalHom Γm Γ Op finalize q hloc hsound hcomp hfaithful
  refine ⟨fun e => hh 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1), fun w a b hab hb => ?_⟩
  have hμ : measureOf hh = fun p => hh 0 1 [p.1] (Nat.zero_le 1) (Nat.le_refl 1) := by
    funext p
    have hr : p.2 + 1 ≤ (List.replicate (p.2 + 1) p.1).length := by simp
    refine hunit p.2 0 _ _
      (h_realized Γm Γ Op finalize q hcomp p.2 (p.2 + 1) _ (Nat.le_succ _) hr)
      (h_realized Γm Γ Op finalize q hcomp 0 1 [p.1] (Nat.zero_le 1) (Nat.le_refl 1)) ?_
    show finalize p.2 (p.2 + 1) (hh p.2 (p.2 + 1) _ (Nat.le_succ _) hr)
      = finalize 0 1 (hh 0 1 [p.1] (Nat.zero_le 1) (Nat.le_refl 1))
    rw [h_finalize Γm Γ Op finalize q hcomp p.2 (p.2 + 1) _ (Nat.le_succ _) hr,
      h_finalize Γm Γ Op finalize q hcomp 0 1 [p.1] (Nat.zero_le 1) (Nat.le_refl 1)]
    apply hblind
    rw [slice_one _ hr, slice_one [p.1] (Nat.le_refl 1)]
    simp
  rw [← indexedFold_raw Γm (fun e => hh 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1)), ← hμ,
    indexedFold_measureOf Γm hhom w hab hb, h_finalize Γm Γ Op finalize q hcomp a b w hab hb]

end Log.Boundary
