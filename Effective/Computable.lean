import Core
import Log.ListModel
import Mathlib.Computability.Halting

/-!
# Computable — the trichotomy at the computable stratum

The Turing-computability analogue of `Core`'s oracle-stratum results: every
`Decidable` hypothesis a Lean-internal decidability waypoint would carry is replaced
by an independently-**posited** `Computable`/`ComputablePred` hypothesis. `Core` stays
Mathlib-free; this package is the one bridge that takes the dependency.

## `Decidable` and `ComputablePred` are logically independent

`Classical.propDecidable` gives *every* predicate a `Decidable` instance, including
the halting predicate, yet Mathlib proves that exact predicate is not `ComputablePred`
(`ComputablePred.halting_problem`). No closure lemma repairs this, so every
`Computable`/`ComputablePred` hypothesis below is posited as a bare argument — never
derived from a `Decidable` instance, `Classical.propDecidable`, or any
classical/noncomputable source.

## The computable stratum is an instance of `Factoring.Stratum`

`computable` below is the stratum with `Primcodable` encodings, `ComputablePred`
verifiers, and `Computable` maps, and `computable_closed` is its closure. The
biconditionals are then `Core`'s theorems at this instance: `characterization`
is `Factoring.characterization` at this stratum, over any record type and any
reflexive growth, inclusion as much as prefix, and the snapshot form is
`Factoring.snapshot` at this stratum. `Factoring.Verifiable.certifiable` gives the
certifiability trilemma's impossibility corner
(`certifiability_trilemma_impossibility`). At this stratum the erasure lemma
holds as at the oracle: every presence claim endures exactly when growth erases
nothing (`presence_endures_iff_erases_nothing`).

## The factoring is canonical

A claim has four verification questions, snapshot or enduring, at the oracle
or at this stratum. `factoring_canonical` answers each by the three conditions
(determination; computable certifiability of the claim; monotonicity), and
shows by `Factoring.unique_fibred` that any factoring into a condition on the
claim, one on the power asked only of claims meeting it, and one on growth,
each vacuous where its part is trivial, has those same factors.
Each question is `Factoring.Verifiable` at a stratum, along the growth or along
equality, so each is one application of `Factoring.characterization` or
`Factoring.snapshot`. `hCComp : Computable Γ.C` enters
both directions: the forward one reindexes the verifier along `(w, t) ↦ (Γ.C w, t)`
to get the checker, and the reverse one evaluates `Γ.C` inside the enduring
verifier's `VC` check (or the snapshot verifier's equality).

## Two closure lemmas absent from Mathlib under this name

`ComputablePred` is closed under composition and under `∧` — present in Mathlib for
negation (`ComputablePred.not`) but not for `∧`; `ComputablePred.and` below is the
closure lemma, built from `Primrec.and` (`Bool.and` is primitive recursive) and core's
`decide_and`. `ComputablePred.comp` is the companion composition lemma (composing a
`ComputablePred` with a `Computable` map), needed at every projection site.

The certificate type of any scheme witnessing a computable-stratum existential must
itself carry a `[Primcodable _]` instance for `ComputablePred` over it to even be
stated — a requirement `Decidable` never had. `Factoring.Verifiable` bundles
this instance as data inside its existential, which is `Stratum.Enc` at this
instance.

## The snapshot-only leg: raw `Comm` equality, not `VC`

The enduring construction's verifier checks `Γ.VC`; the snapshot leg is the same
construction at the discrete growth (`Factoring.eqCommitment`), whose extension check
is **raw equality** of committed values, since a snapshot verifier commits to *this*
record, not one reached from an earlier one via monotonicity. At the decidable-Lean waypoint that equality needs its own hypothesis
(`Decidable (a = b)` on `Comm`, unrelated to `Chk` or `Γ.VC`'s decidability). At the
computable stratum that hypothesis **dissolves**: equality on any `[Primcodable Comm]`
type is `PrimrecRel` via Mathlib's encode-then-compare construction (`Primrec.eq`),
needing no case analysis on `Comm` itself — so the snapshot form here needs no
`Comm`-equality hypothesis at all, a genuinely cheaper antecedent than the
decidable-waypoint analogue.
-/

namespace Effective

open Factoring

/-! ## Closure lemmas for `ComputablePred`, absent from Mathlib under this name -/

/-- `ComputablePred` composed with a `Computable` map is `ComputablePred`. -/
theorem ComputablePred.comp {α β} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : ComputablePred p) (hf : Computable f) : ComputablePred (fun a => p (f a)) := by
  obtain ⟨hpd, hpc⟩ := hp
  exact ⟨fun a => hpd (f a), hpc.comp hf⟩

/-- `ComputablePred` closed under `∧`. -/
theorem ComputablePred.and {α} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨hpd, hpc⟩ := hp
  obtain ⟨hqd, hqc⟩ := hq
  -- Built explicitly (not via `haveI`/`inferInstance`): `haveI` erases the witness's
  -- transparency, which would make the `Decidable` instance this proof supplies
  -- non-defeq to the one `Bool.decide_and` needs to line up against `hpd`/`hqd` below.
  refine ⟨fun a => @instDecidableAnd (p a) (q a) (hpd a) (hqd a), ?_⟩
  have hcomp : Computable (fun a => decide (p a) && decide (q a)) :=
    Computable₂.comp Primrec.and.to_comp hpc hqc
  refine Computable.of_eq hcomp (fun a => ?_)
  exact (@Bool.decide_and (p a) (q a)
    (@instDecidableAnd (p a) (q a) (hpd a) (hqd a)) (hpd a) (hqd a)).symm

variable {Entry Context : Type} [Primcodable Entry]

/-! ## The computable stratum as a `Stratum` instance -/

/-- The computable stratum: `Primcodable` encodings, `ComputablePred` verifiers,
    `Computable` maps. Reducible, so that instance search sees an encoding
    `computable.Enc α` as the `Primcodable α` it is. -/
abbrev computable : Stratum.{0} where
  Enc α := Primcodable α
  prod ea eb := @Primcodable.prod _ _ ea eb
  Dec ea p := @ComputablePred _ ea p
  Fn ea eb f := @Computable _ _ ea eb f

/-- The computable stratum is closed: `ComputablePred.comp`/`and` above for the
    verifiers, Mathlib's `Computable.comp`/`fst`/`snd`/`pair` for the maps. -/
theorem computable_closed : computable.Closed where
  dec_comp hp hf := ComputablePred.comp hp hf
  dec_and hp hq := ComputablePred.and hp hq
  fn_comp hg hf := hg.comp hf
  fn_fst := Computable.fst
  fn_snd := Computable.snd
  fn_pair hf hg := hf.pair hg

/-- **The characterization at the computable stratum, over any reflexive growth.** For
    records of any `Primcodable` type growing by a reflexive relation `G`, and a
    commitment whose function is `Computable` and whose extension check is
    `ComputablePred`, a claim has an enduring scheme with a `ComputablePred`
    verifier iff a `ComputablePred` checker reading only the record decides it and
    it is monotone over `G`. `Factoring.characterization` at this stratum;
    growth by inclusion (`Factoring.inclGrowth`, `present_enduring_incl` below)
    is an instance as much as growth by prefix (`characterization_nonvacuous`). -/
theorem characterization {R X Comm : Type} [Primcodable R] [Primcodable Comm]
    {G : Factoring.Growth R} (Γ : Factoring.Commitment G Comm) [Primcodable Γ.VCProof]
    (hC : Computable Γ.C)
    (hVC : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C G.grow φ ↔
      Factoring.Certifiable computable (inferInstance : Primcodable R) φ ∧
        Factoring.Monotone G φ :=
  Factoring.characterization computable_closed Γ inferInstance hC hVC φ

/-- The certifiability trilemma's impossibility corner: sound, complete, computable
    — pick two. A claim no computable checker decides has no verifier with a
    `ComputablePred` check, over any `Computable` commitment function and along
    any reflexive relation — equality for a snapshot, the growth for endurance;
    a verifier's completeness is part of its definition, so the statement is
    the missing soundness-with-computability. It is the reading behind the
    static-analysis trilemma (Rice): a verifier within the checker's power that
    is sound and complete would decide a property no computable checker
    certifies. The contrapositive of `Factoring.Verifiable.certifiable`. -/
theorem certifiability_trilemma_impossibility {R X Comm : Type} [Primcodable R]
    [Primcodable Comm] (C : R → Comm) (hC : Computable C) {reach : R → R → Prop}
    (hrefl : ∀ w, reach w w) (φ : R → X → Prop)
    (hnc : ¬ Factoring.Certifiable computable (inferInstance : Primcodable R) φ) :
    ¬ Factoring.Verifiable computable (inferInstance : Primcodable Comm) C reach φ :=
  fun hv => hnc (hv.certifiable computable_closed hC hrefl)

/-! ## The factoring is canonical, at the oracle and computable strata

`Factoring.unique_fibred` instantiated with the list model's own marginals: of a
claim's four verification questions, snapshot or enduring at the oracle or the
computable stratum, the three conditions are the factors, and any other
factoring by parts has the same factors. -/

/-- Verification of a list-model claim over `Γ`, indexed by the stratum's power
    (`false` the oracle, `true` the computable stratum) and by growth (`false`
    the snapshot, `true` growth by prefix). -/
def verification {Comm : Type} [Primcodable Comm] (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    Bool → Bool → Claim Entry Context → Prop
  | false, false, φ => Factoring.Verifiable oracle () Γ.C Eq φ
  | true, false, φ => Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C Eq φ
  | false, true, φ => Factoring.Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ
  | true, true, φ =>
    Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C (prefixGrowth Entry).grow φ

/-- **The factoring is canonical.** Over a commitment whose function is
    `Computable` and whose extension check is `ComputablePred`: each of the four
    verification questions is determination, then computable certifiability
    of the claim if the stratum is the computable one, then monotonicity if the
    growth is the record's (existence); and any factoring into a condition `A`
    on the claim, a condition `B` on the power asked only of claims meeting `A`
    and vacuous at the oracle, and a condition `C` on growth vacuous for the
    snapshot, has `A` determination, `B` computable certifiability, and `C`
    monotonicity on the determined claims (uniqueness). -/
theorem factoring_canonical {Comm : Type} [Primcodable Comm] (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    [Primcodable Γ.VCProof] (hCComp : Computable Γ.C)
    (hVCComp : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    (∀ s g (φ : Claim Entry Context), verification Γ s g φ ↔
        ∃ _ : Factoring.Determined φ, (s = true → Factoring.Certifiable computable
          (inferInstance : Primcodable (Record Entry)) φ) ∧ (g = true → Factoring.Monotone (prefixGrowth Entry) φ)) ∧
    ∀ (A : Claim Entry Context → Prop) (B : Bool → ∀ φ, A φ → Prop)
      (C : Bool → Claim Entry Context → Prop),
      (∀ s g φ, verification Γ s g φ ↔ ∃ a : A φ, B s φ a ∧ C g φ) →
      (∀ φ a, B false φ a) → (∀ φ, C false φ) →
        (∀ φ, A φ ↔ Factoring.Determined φ) ∧ (∀ φ (a : A φ), B true φ a ↔
          Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) ∧
          (∀ φ, Factoring.Determined φ → (C true φ ↔ Factoring.Monotone (prefixGrowth Entry) φ)) := by
  let Cert : Claim Entry Context → Prop :=
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
  have hcert : ∀ φ : Claim Entry Context, Cert φ ↔ Factoring.Determined φ ∧ Cert φ :=
    fun _ => ⟨fun h => ⟨h.determined, h⟩, And.right⟩
  have m_oo : ∀ φ : Claim Entry Context, verification Γ false false φ ↔ Factoring.Determined φ :=
    snapshot_oracle Γ
  have m_co : ∀ φ : Claim Entry Context,
      verification Γ true false φ ↔ Factoring.Determined φ ∧ Cert φ := fun φ =>
    (Factoring.snapshot computable_closed Γ.C (prefix_commitment_binds Γ) hCComp
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Comm))) φ).trans (hcert φ)
  have m_oe : ∀ φ : Claim Entry Context, verification Γ false true φ ↔
      Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ := fun φ =>
    characterization_oracle Γ φ
  have m_ce : ∀ φ : Claim Entry Context, verification Γ true true φ ↔
      (Factoring.Determined φ ∧ Cert φ) ∧ Factoring.Monotone (prefixGrowth Entry) φ :=
    fun φ => (characterization Γ hCComp hVCComp φ).trans (and_congr_left' (hcert φ))
  refine ⟨fun s g φ => ?_, fun A B C hfac hB hC =>
    Factoring.unique_fibred Factoring.Determined Cert (Factoring.Monotone (prefixGrowth Entry)) (verification Γ) m_oo m_co m_oe
      A B C hfac hB hC⟩
  cases s <;> cases g
  · exact (m_oo φ).trans ⟨fun hd => ⟨hd, nofun, nofun⟩, fun ⟨hd, _⟩ => hd⟩
  · exact (m_oe φ).trans ⟨fun ⟨hd, hm⟩ => ⟨hd, nofun, fun _ => hm⟩,
      fun ⟨hd, _, hm⟩ => ⟨hd, hm rfl⟩⟩
  · exact (m_co φ).trans ⟨fun ⟨hd, hc⟩ => ⟨hd, fun _ => hc, nofun⟩,
      fun ⟨hd, hc, _⟩ => ⟨hd, hc rfl⟩⟩
  · exact (m_ce φ).trans ⟨fun ⟨⟨hd, hc⟩, hm⟩ => ⟨hd, fun _ => hc, fun _ => hm⟩,
      fun ⟨hd, hc, hm⟩ => ⟨⟨hd, hc rfl⟩, hm rfl⟩⟩

/-! ## Non-vacuity — a contentful computable-stratum witness -/

/-- Equality on any `Primcodable` type is `PrimrecRel` via Mathlib's encode-then-
    compare construction (`Primrec.eq`), genuinely weaker than `[DecidableEq Entry]`
    since it needs no case analysis on `Entry` itself, only `[Primcodable Entry]`.
    Composed with `PrimrecRel.exists_mem_list` and reindexed to a fixed `e`, this
    gives list membership as `ComputablePred` without ever invoking `Decidable`. -/
theorem entryMemComputable (e : Entry) :
    ComputablePred (fun p : Record Entry × Unit => e ∈ p.1) := by
  have hMem : PrimrecRel (fun (L : List Entry) (b : Entry) => ∃ a ∈ L, a = b) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hMemComp : ComputablePred (fun q : List Entry × Entry => ∃ a ∈ q.1, a = q.2) :=
    PrimrecPred.computablePred hMem
  -- `hf`'s type is ascribed explicitly, fixing `α`/`f` before `.comp` runs. `hComp`
  -- is deliberately left *unascribed*: ascribing its result type here (even with
  -- `hf` already pinned) lets elaboration's expected-type pass on
  -- `ComputablePred.comp`'s conclusion `fun a => ?p (?f a)` unify `?p := Exists`
  -- directly against `∃ a ∈ p.1, a = e` before `hMemComp`'s own type is consulted.
  have hf : Computable (fun p : Record Entry × Unit => (p.1, e)) :=
    Computable.pair Computable.fst (Computable.const e)
  have hComp := ComputablePred.comp hMemComp hf
  -- `hComp`'s predicate is the un-beta-reduced `(fun q => ∃ x ∈ q.1, x = q.2) (p.1,
  -- e)`; `dsimp only` reduces the `Prod.fst`/`.snd` projections before `rintro`'s
  -- `rfl` pattern substitutes — `▸` fails here since it rewrites syntactically and
  -- the un-dsimp'd goal never literally displays `e`.
  refine hComp.of_eq (fun p => ?_)
  dsimp only
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨e, h, rfl⟩

omit [Primcodable Entry] in
/-- `w ⊑ w'` restated as a single list equality, unconditionally: if `w ⊑ w'` then
    `w'.take w.length = w` is `List.take_left`; conversely, given `w'.take w.length =
    w`, `List.take_append_drop` exhibits `w'.drop w.length` as the extension witness
    once `w'.take w.length` is rewritten to `w`. This reformulation — not `⊑`'s own
    `∃`-shaped definition — is what `extComputable` below shows `ComputablePred`. -/
theorem ext_iff_take (w w' : Record Entry) : w ⊑ w' ↔ w'.take w.length = w := by
  constructor
  · rintro ⟨u, rfl⟩
    exact List.take_left
  · intro h
    -- `rw [← h]` on the raw goal `w' = w ++ w'.drop w.length` would rewrite *both*
    -- occurrences of `w` (including the one inside `w.length` on the RHS),
    -- corrupting the drop-index; routing through `calc` rewrites only the isolated
    -- `w'.take w.length` subterm `h` names.
    refine ⟨w'.drop w.length, ?_⟩
    calc w' = w'.take w.length ++ w'.drop w.length := (List.take_append_drop _ _).symm
      _ = w ++ w'.drop w.length := by rw [h]

/-- `Factoring.idCommitment`'s `VC`, restated at the computable stratum:
    `ComputablePred` via `ext_iff_take` and `Primrec.list_take`/`Primrec.list_length`/
    `Primrec.eq` — all `[Primcodable Entry]`-only, no `[DecidableEq Entry]`. -/
theorem extComputable :
    ComputablePred (fun p : Record Entry × Record Entry × Unit => p.1 ⊑ p.2.1) := by
  have htake : Computable (fun p : Record Entry × Record Entry × Unit => p.2.1.take p.1.length) :=
    Computable₂.comp Primrec.list_take.to_comp
      (Primrec.list_length.to_comp.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hEqComp : ComputablePred (fun q : Record Entry × Record Entry => q.1 = q.2) :=
    PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq (Record Entry)))
  have hf : Computable (fun p : Record Entry × Record Entry × Unit => (p.2.1.take p.1.length, p.1)) :=
    Computable.pair htake Computable.fst
  -- `hComp` left unascribed — see `entryMemComputable`'s identical note.
  have hComp := ComputablePred.comp hEqComp hf
  exact hComp.of_eq (fun p => (ext_iff_take p.1 p.2.1).symm)

-- Registered explicitly rather than left to instance search: synthesizing
-- `Primcodable idCommitment.VCProof` on demand does not reliably unfold the
-- `def`-hidden `VCProof` field to `Unit`; naming the instance up front sidesteps
-- that.
instance : Primcodable (idCommitment (Entry := Entry)).VCProof :=
  inferInstanceAs (Primcodable Unit)

/-- The identity commitment's function is computable. -/
theorem idCommitment_C_computable : Computable (idCommitment (Entry := Entry)).C := by
  show Computable (@id (Record Entry))
  exact Computable.id

/-- The identity commitment's extension check is computable: it is `⊑`
    (`extComputable`). -/
theorem idCommitment_VC_computablePred :
    ComputablePred (fun p : Record Entry × Record Entry × Unit =>
      (idCommitment (Entry := Entry)).VC p.1 p.2.1 p.2.2) := by
  show ComputablePred (fun p : Record Entry × Record Entry × Unit => p.1 ⊑ p.2.1)
  exact extComputable

/-- A presence claim is computably certifiable: membership of a fixed entry
    is `ComputablePred` (`entryMemComputable`). -/
theorem present_certifiable (Context : Type) (e : Entry) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (present Context e) :=
  ⟨Unit, inferInstance, fun w _ => e ∈ w, entryMemComputable e,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- An absence claim is computably certifiable: it is the negation of a
    presence claim's checker (`entryMemComputable`). -/
theorem absenceClaim_certifiable (Context : Type) (e : Entry) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (Factoring.absenceClaim Context e) :=
  ⟨Unit, inferInstance, fun w _ => e ∉ w, ComputablePred.not (entryMemComputable e),
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- The computable-stratum contentful non-vacuity witness: a presence claim has
    an enduring verifier with a `ComputablePred` check over `idCommitment`, at
    prefix growth — via `characterization`'s ⟸ direction, so the computable
    characterization genuinely bites on a claim with real content, not just a
    vacuous one. -/
theorem characterization_nonvacuous (Context : Type) (e : Entry) :
    Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
      (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow (present Context e) :=
  (characterization idCommitment idCommitment_C_computable idCommitment_VC_computablePred _).mpr
    ⟨present_certifiable Context e, present_monotone e⟩

/-! ## Growth by inclusion, at the computable stratum -/

/-- Membership `a ∈ L` is `PrimrecRel`: `Primrec.eq` under
    `PrimrecRel.exists_mem_list`, arguments swapped. -/
theorem memRel : PrimrecRel (fun (a : Entry) (L : List Entry) => a ∈ L) := by
  have h : PrimrecRel (fun (L : List Entry) (b : Entry) => ∃ a ∈ L, a = b) :=
    PrimrecRel.exists_mem_list Primrec.eq
  exact (PrimrecPred.comp h
    (Primrec.pair Primrec.snd Primrec.fst : Primrec (fun p : Entry × List Entry => (p.2, p.1)))).of_eq
    fun p => by simp

/-- `Factoring.inclIdCommitment`'s extension check, inclusion, is `ComputablePred`. -/
theorem inclComputable :
    ComputablePred (fun p : Record Entry × Record Entry × Unit => Incl p.1 p.2.1) := by
  have h : PrimrecRel (fun (L L' : List Entry) => ∀ a ∈ L, a ∈ L') :=
    PrimrecRel.forall_mem_list memRel
  exact (PrimrecPred.computablePred (PrimrecPred.comp h (Primrec.pair Primrec.fst
    (Primrec.fst.comp Primrec.snd) :
      Primrec (fun p : Record Entry × Record Entry × Unit => (p.1, p.2.1))))).of_eq
    fun _ => Iff.rfl

instance : Primcodable (inclIdCommitment (Entry := Entry)).VCProof :=
  inferInstanceAs (Primcodable Unit)

/-- Non-vacuity of `characterization` at inclusion: a presence claim has an
    enduring scheme with a `ComputablePred` verifier over the identity commitment to
    a record growing by inclusion. -/
theorem present_enduring_incl (Context : Type) (e : Entry) :
    Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
      (inclIdCommitment (Entry := Entry)).C (inclGrowth Entry).grow (present Context e) :=
  (characterization inclIdCommitment Computable.id inclComputable _).mpr
    ⟨present_certifiable Context e, fun _ _ _ h hincl => hincl e h⟩

/-! ## Erasure at the computable stratum -/

/-- **Presence endures exactly when growth erases nothing, at the computable
    stratum.** For records over a `Primcodable` alphabet growing by any
    reflexive relation `G`, and a commitment to `G` whose function is
    `Computable` and whose extension check is `ComputablePred`, every claim
    that an entry is present has an enduring scheme with a `ComputablePred`
    verifier iff `G` is contained in inclusion. Necessity is
    `Factoring.erases_nothing_of_presence_verifiable`, which holds at every
    stratum. Sufficiency needs a computable checker for membership, which a
    `Primcodable` alphabet supplies with no decidable-equality instance
    (`entryMemComputable`); growth that erases nothing keeps each presence
    claim monotone, and `characterization`'s sufficiency builds the scheme. -/
theorem presence_endures_iff_erases_nothing [Nonempty Context] (G : Factoring.Growth (Record Entry))
    {Comm : Type} [Primcodable Comm] (Γ : Factoring.Commitment G Comm) [Primcodable Γ.VCProof]
    (hC : Computable Γ.C)
    (hVC : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    ErasesNothing G ↔
      ∀ e, Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C G.grow
        (present Context e) :=
  ⟨fun h e => (characterization Γ hC hVC _).mpr
      ⟨⟨Unit, inferInstance, fun w _ => e ∈ w, entryMemComputable e,
          fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩,
        fun w w' _ he hg => h w w' hg e he⟩,
    erases_nothing_of_presence_verifiable G⟩


/-! ## Designs at the computable stratum -/

/-- **Over a computable design, certifiability given the context is
    certifiability under the design, on the claims the design determines.**
    `Factoring.certifiableUnder_iff_given` at the computable stratum, where
    equality of recorded values is decidable for free (`Primrec.eq`). A design
    within a domain, `d (w, rec w ξ)`, meets the hypothesis when `d` and `rec`
    are computable. -/
theorem certifiableUnder_iff_given {R X D : Type} [Primcodable R] [Primcodable X]
    [Primcodable D] {o : R → X → D} (ho : Computable (fun p : R × X => o p.1 p.2))
    {φ : R → X → Prop} (hd : Factoring.DeterminedUnder o φ) :
    Factoring.CertifiableUnder computable (inferInstance : Primcodable R)
        (inferInstance : Primcodable D) o φ ↔
      Factoring.CertifiableGiven computable (inferInstance : Primcodable R)
        (inferInstance : Primcodable X) φ :=
  Factoring.certifiableUnder_iff_given computable_closed ho
    (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq D))) hd

end Effective
