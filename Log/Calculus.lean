import Core.Maps.Calculus
import Log.Indexed

/-!
# Log.Calculus — the log's fold host

**Rank: structures (3), the log; the verdict side.** It reads the maps
(`Core.Maps.Calculus`: `Host`, `Term`, `Term.ty`, `Term.sound`) and the
foundation's three conditions, and contributes the log's host for them. The
three soundness theorems that a host owes (`FAtom.det_sound`,
`FAtom.given_sound`, `FAtom.mono_sound`) are proved once for the fold atoms;
`exact_presentation` and `blind_kind` show the typing loses no claim and
types a blind one weakest; `full_endures` reads a full type as an enduring
claim, the step the evidence record's coupling corollary takes
(`Evidence.standsOnSeeds_verifiable`); and `no_exact_profile_rule` is
Composition at the log, which `Effective.Profiles.no_exact_profile_rule`
reads at the computable stratum.

`Core.Maps.Calculus` types a term over any host by reading each atom's
type off its form. This module gives the log its host (`foldHost`): an
atom folds a window of the record through a monoid and tests the summary,
and each of the three bits is read off one part of the atom's form.

* **D by signature.** A test either reads the summary alone (`Test.log`) or
  the summary and the context (`Test.world`); a log test cannot mention the
  context, so its atom is determined (`foldClaim_determined`).
* **M by form.** The window is the first `n` entries, which must exist
  (`Window.fixed`), or the whole record (`Window.whole`); appending cannot
  touch the first `n` entries, so a fixed window is monotone
  (`foldClaim_fixed_monotone`). Monotonicity of a whole-record claim is
  earned by writing it under ◆, `exists_is_once_last` being the example:
  "some entry is `e₀`" is ◆ of "the last entry is `e₀`".
* **C by form.** The stratum's language (`Lang`) is the domain's: codes for
  folds and for tests, each test reading the summary and a certificate, with
  two theorems proved once for the language — its folds are maps of the
  stratum (`Lang.fold_fn`), its tests are verifier predicates
  (`Lang.test_dec`) — and two facts of the stratum's encoding of records,
  that taking a prefix is a map (`Lang.take_fn`) and that a length bound is
  a verifier predicate (`Lang.len_dec`). An atom is either written in the
  language (`FAtom.program`), saying that some certificate passes its test,
  or given as raw functions (`FAtom.raw`); the first earns C and the second
  does not. The checker is the atom's own computation
  (`foldClaim_certifiableGiven`): nothing is attached to the atom, and two
  atoms of the same form have the same type: the form is three bits
  (`Form`), and the type reads only them (`FAtom.kind_eq_kindOf`). The
  certificate is what lets a language reach every certifiable claim: those
  are the existential closure of the stratum's verifier predicates, not the
  verifier predicates themselves.

The language is a parameter because certifiability at the leaves is the
domain's: Rice forbids reading it off arbitrary code, so the obligation is
discharged once per language rather than once per atom. At the oracle
stratum it is empty; at the computable stratum `Effective.Language` gives a
deep-embedded language and proves its two theorems by cases on its codes,
and gives a complete one (`Effective.Language.codeLang`).

**What the form earns.** Any claim can be written: written blind — the
record itself as the summary, the claim as a context-reading test over the
whole record — it is typed as owing everything (`blind_den`, `blind_kind`).
Given a language complete for the stratum, every claim has a presentation
whose calculated type is exactly its profile (`exact_presentation`), so the
typing loses no claim; choosing that presentation is not effective. At the
computable stratum such a language exists, its tests programs run for as
many steps as the certificate gives
(`Effective.Language.exact_presentation_computable`). A term whose
calculated type is full denotes a claim that is certifiable and monotone
(`full_endures`), the two conditions the characterization asks of an
enduring claim. No rule over profiles is exact, at any stratum
(`no_exact_profile_rule`): a compound may be typed below its claim's
profile, which is why no choice of presentation is forced.
`Effective.Profiles.no_exact_profile_rule` is this theorem's instance at
the computable stratum.

**What is cited.** The nearest existing logic combining window aggregates
with ◆ is first-order temporal logic with aggregations (D. Basin, F.
Klaedtke, S. Marinovic and E. Zălinescu, *Monitoring of temporal
first-order properties with aggregations*, Form. Methods Syst. Des. 46,
2015, §2). Its aggregates are functions of multisets, so the
order-sensitive folds over indexed entries here are not among them. A
fold's two parts, the measure of each indexed entry and the monoid that
combines them, are K. Tangwongsan, M. Hirzel, S. Schneider and K.-L. Wu's
lift and combine (*General incremental sliding-window aggregation*,
PVLDB 8(7), 2015).
-/

namespace Log.Calculus

open Factoring Log.Indexed

universe u

variable {Entry X : Type}

/-! ## Folds, tests, windows

An atom's fold is `Log.Indexed.indexedFold` over the window `[0, n)`: each
entry, paired with its index, measured by `μ : Entry × Nat → N`, the
measures combined left to right. It is the one fold the boundary theorem
and the window schemes are stated over. -/

/-- A test of a summary: one that reads the summary alone, or the summary
    and the context. Its signature is the D bit. -/
inductive Test (N X : Type) where
  | log (p : N → Prop)
  | world (p : N → X → Prop)

/-- What a test says of a summary in a context. -/
def Test.eval {N : Type} : Test N X → N → X → Prop
  | .log p, n, _ => p n
  | .world p, n, ξ => p n ξ

/-- Whether a test reads the summary alone. -/
def Test.isLog {N : Type} : Test N X → Bool
  | .log _ => true
  | .world _ => false

/-- A test of a summary and a certificate, with the certificate fixed: a
    test of the summary, of the same signature. -/
def Test.at {N W : Type} : Test (N × W) X → W → Test N X
  | .log p, k => .log (fun n => p (n, k))
  | .world p, k => .world (fun n ξ => p (n, k) ξ)

theorem Test.at_eval {N W : Type} (t : Test (N × W) X) (k : W) (n : N) (ξ : X) :
    (t.at k).eval n ξ = t.eval (n, k) ξ := by
  cases t <;> rfl

theorem Test.at_isLog {N W : Type} (t : Test (N × W) X) (k : W) : (t.at k).isLog = t.isLog := by
  cases t <;> rfl

/-- The window a fold reads: the first `n` entries, which must exist, or
    the whole record. Its form is the M bit. -/
inductive Window where
  | fixed (n : Nat)
  | whole

/-- Whether the window is fixed. -/
def Window.isFixed : Window → Bool
  | .fixed _ => true
  | .whole => false

/-- Where a window ends in a record: `[0, n)` for a fixed window, the whole
    record otherwise. -/
def Window.bound : Window → Record Entry → Nat
  | .fixed n, _ => n
  | .whole, w => w.length

/-- The claim of a fold: the window exists, and the test holds of its fold. -/
def foldClaim {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) (t : Test N X)
    (win : Window) : Claim Entry X :=
  fun w ξ => win.bound w ≤ w.length ∧ t.eval (indexedFold M μ w 0 (win.bound w)) ξ

section Claims

variable {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) (t : Test N X)

/-- Over the whole record, a fold claim is its test of the record's fold. -/
theorem foldClaim_whole_iff (w : Record Entry) (ξ : X) :
    foldClaim M μ t .whole w ξ ↔ t.eval (indexedFold M μ w 0 w.length) ξ :=
  and_iff_right (Nat.le_refl _)

/-- Over a fixed window, a fold claim is the window's existence and its
    test of the prefix's fold. -/
theorem foldClaim_fixed_iff (n : Nat) (w : Record Entry) (ξ : X) :
    foldClaim M μ t (.fixed n) w ξ ↔ n ≤ w.length ∧ t.eval (indexedFold M μ w 0 n) ξ :=
  Iff.rfl

/-- A log test makes its fold claim determined, whatever the window. -/
theorem foldClaim_determined (win : Window) (h : t.isLog = true) :
    Determined (foldClaim M μ t win) := by
  cases t with
  | log _ => exact fun _ _ _ => Iff.rfl
  | world _ => exact absurd h (by simp [Test.isLog])

/-- A fixed window makes its fold claim monotone, whatever the test:
    appending cannot touch the first `n` entries once they exist. -/
theorem foldClaim_fixed_monotone (n : Nat) :
    Monotone (prefixGrowth Entry) (foldClaim M μ t (.fixed n)) := by
  rintro w w' ξ h ⟨u, rfl⟩
  obtain ⟨hn, ht⟩ := (foldClaim_fixed_iff M μ t n w ξ).mp h
  refine (foldClaim_fixed_iff M μ t n _ ξ).mpr ⟨by simp; omega, ?_⟩
  rwa [indexedFold_local M μ (w ++ u) w (by simp only [slice, List.take_append_of_le_length hn])]

end Claims

/-! ## The language of the stratum -/

variable (Entry X) {S : Stratum.{u}} (eR : S.Enc (Record Entry)) (eX : S.Enc X)

/-- **The language of the stratum**, the domain's: codes for folds, each
    with its carrier, encoding, monoid and measure, and codes for tests of
    each carrier, each test reading the summary and a **certificate** of
    its own encoded type. A program atom asserts that some certificate
    passes its test (`FAtom.den`): the stratum's certifiable claims are the
    existential closure of its verifier predicates, and the certificate is
    what lets a language present every one of them (`Lang.Complete`). Its theorems are
    proved once for the language: every coded fold is a map of the stratum
    (`fold_fn`), every coded test a verifier predicate of the summary, the
    certificate and the context (`test_dec`); and the stratum's encoding of
    records takes prefixes (`take_fn`) and decides length bounds
    (`len_dec`). -/
structure Lang where
  /-- The codes for folds. -/
  Code : Type
  /-- Each fold's carrier. -/
  N : Code → Type
  /-- Each carrier's encoding in the stratum. -/
  eN : (c : Code) → S.Enc (N c)
  /-- Each fold's monoid. -/
  M : (c : Code) → FoldMonoid (N c)
  /-- Each fold's measure of an indexed entry. -/
  measure : (c : Code) → Entry × Nat → N c
  /-- The codes for tests of each carrier. -/
  TCode : Code → Type
  /-- Each test code's certificate type. -/
  W : (c : Code) → TCode c → Type
  /-- Each certificate type's encoding in the stratum. -/
  eW : (c : Code) → (t : TCode c) → S.Enc (W c t)
  /-- Each test code's test, of the summary and a certificate. -/
  test : (c : Code) → (t : TCode c) → Test (N c × W c t) X
  /-- Every coded fold is a map of the stratum. -/
  fold_fn : ∀ c, S.Fn eR (eN c) (fun w => indexedFold (M c) (measure c) w 0 w.length)
  /-- Every coded test is a verifier predicate of the stratum. -/
  test_dec : ∀ c t, S.Dec (S.prod (S.prod (eN c) (eW c t)) eX) (fun p => (test c t).eval p.1 p.2)
  /-- Taking a prefix is a map of the stratum. -/
  take_fn : ∀ n, S.Fn eR eR (List.take n)
  /-- A length bound is a verifier predicate of the stratum. -/
  len_dec : ∀ n, S.Dec eR (fun w : Record Entry => n ≤ w.length)

variable {Entry X eR eX}

/-- **The checker is the fold's own computation.** A fold whose map and
    test are the stratum's has a claim — some certificate passes the test
    of the window's fold — certifiable given the context, over either
    window, at any closed stratum: the checker reruns the fold on the
    record (its prefix, for a fixed window, with the length bound) and
    tests the summary and the certificate against the context. -/
theorem foldClaim_certifiableGiven (hS : S.Closed) (L : Lang Entry X eR eX) {N W : Type}
    {eN : S.Enc N} {eW : S.Enc W} {M : FoldMonoid N} {μ : Entry × Nat → N} {t : Test (N × W) X}
    (hfold : S.Fn eR eN (fun w => indexedFold M μ w 0 w.length))
    (htest : S.Dec (S.prod (S.prod eN eW) eX) (fun p => t.eval p.1 p.2)) (win : Window) :
    CertifiableGiven S eR eX (fun w ξ => ∃ k, foldClaim M μ (t.at k) win w ξ) := by
  have hw : S.Fn (S.prod (S.prod eR eX) eW) eR (fun q : (Record Entry × X) × W => q.1.1) :=
    hS.fn_comp hS.fn_fst hS.fn_fst
  have hx : S.Fn (S.prod (S.prod eR eX) eW) eX (fun q : (Record Entry × X) × W => q.1.2) :=
    hS.fn_comp hS.fn_snd hS.fn_fst
  have hk : S.Fn (S.prod (S.prod eR eX) eW) eW (fun q : (Record Entry × X) × W => q.2) := hS.fn_snd
  cases win with
  | whole =>
    refine ⟨W, eW, fun p k => t.eval (indexedFold M μ p.1 0 p.1.length, k) p.2,
      hS.dec_comp htest (hS.fn_pair (hS.fn_pair (hS.fn_comp hfold hw) hk) hx), fun p _ => ?_⟩
    exact exists_congr fun k => (foldClaim_whole_iff M μ (t.at k) p.1 p.2).trans
      (by rw [Test.at_eval])
  | fixed n =>
    refine ⟨W, eW,
      fun p k => n ≤ p.1.length ∧ t.eval (indexedFold M μ (p.1.take n) 0 (p.1.take n).length, k) p.2,
      hS.dec_and (hS.dec_comp (p := fun w : Record Entry => n ≤ w.length) (L.len_dec n) hw)
        (hS.dec_comp htest
          (hS.fn_pair (hS.fn_pair (hS.fn_comp hfold (hS.fn_comp (L.take_fn n) hw)) hk) hx)),
      fun p _ => ?_⟩
    exact exists_congr fun k => (foldClaim_fixed_iff M μ (t.at k) n p.1 p.2).trans
      (by simp only [Test.at_eval, indexedFold_take])

/-! ## Atoms, and the host -/

/-- A fold atom: written in the language — a fold code, a test code and a
    window, asserting that some certificate passes the test of the window's
    fold — or given raw, as a test of the listed entries and a window.
    **The carrier is free** (`raw_free_same`): any arbitrary-carrier fold a
    raw atom could present, folding first and testing the fold (`pull`)
    presents again, with the same claim and the same calculated type, so
    `raw` carries no carrier, monoid or measure of its own — nothing is lost,
    and every atom stays in `Type`, never a universe up. -/
inductive FAtom (L : Lang Entry X eR eX) : Type where
  | program (c : L.Code) (t : L.TCode c) (win : Window)
  | raw (test : Test (List Entry) X) (win : Window)

variable {L : Lang Entry X eR eX}

/-- An atom's claim: its fold claim, under some certificate for a program. -/
def FAtom.den : FAtom L → Claim Entry X
  | .program c t win => fun w ξ => ∃ k, foldClaim (L.M c) (L.measure c) ((L.test c t).at k) win w ξ
  | .raw test win => foldClaim (listMonoid Entry) (fun p => [p.1]) test win

/-- **The calculated type, read off the form**: D from the test's
    signature, C from being written in the language, M from the window. -/
def FAtom.kind : FAtom L → Profile
  | .program c t win => ⟨(L.test c t).isLog, true, win.isFixed⟩
  | .raw test win => ⟨test.isLog, false, win.isFixed⟩

/-- An atom's **form**: written in the language or raw, over a fixed window
    or the whole record, with a log test or a world test. Three bits, and
    nothing about which fold, which test or which window length. -/
structure Form where
  /-- Written in the language (`FAtom.program`), not raw. -/
  program : Bool
  /-- Over a fixed window, not the whole record. -/
  fixed : Bool
  /-- A log test, not a world test. -/
  log : Bool
  deriving DecidableEq

/-- The form of an atom. -/
def FAtom.form : FAtom L → Form
  | .program c t win => ⟨true, win.isFixed, (L.test c t).isLog⟩
  | .raw test win => ⟨false, win.isFixed, test.isLog⟩

/-- The calculated type of a form: D from the test, C from being written in
    the language, M from the window. -/
def FAtom.kindOf (f : Form) : Profile := ⟨f.log, f.program, f.fixed⟩

/-- **The calculated type reads only the form**: two atoms of one form have
    one type. -/
theorem FAtom.kind_eq_kindOf (α : FAtom L) : α.kind = FAtom.kindOf α.form := by
  cases α <;> rfl

/-- The D bit is sound: a log test cannot read the context. -/
theorem FAtom.det_sound (α : FAtom L) (h : α.kind.det = true) : Determined α.den := by
  cases α with
  | program c t win =>
    exact fun w ξ ξ' => exists_congr fun k =>
      foldClaim_determined _ _ _ win (by rw [Test.at_isLog]; exact h) w ξ ξ'
  | raw test win => exact foldClaim_determined (listMonoid Entry) (fun p => [p.1]) test win h

/-- **The C bit is sound by form**, at every closed stratum: derived from
    the language's theorems, never unpacked from the atom. -/
theorem FAtom.given_sound (hS : S.Closed) (α : FAtom L) (h : α.kind.given = true) :
    CertifiableGiven S eR eX α.den := by
  cases α with
  | program c t win =>
    exact foldClaim_certifiableGiven hS L (L.fold_fn c) (L.test_dec c t) win
  | raw => exact absurd h (by simp [FAtom.kind])

/-- **The M bit is sound**: a fixed window is monotone. -/
theorem FAtom.mono_sound (α : FAtom L) (h : α.kind.mono = true) :
    Monotone (prefixGrowth Entry) α.den := by
  cases α with
  | program c t win =>
    cases win with
    | fixed n =>
      exact fun w w' ξ ⟨k, hk⟩ hg => ⟨k, foldClaim_fixed_monotone _ _ _ n w w' ξ hk hg⟩
    | whole => exact absurd h (by simp [FAtom.kind, Window.isFixed])
  | raw test win =>
    cases win with
    | fixed n => exact foldClaim_fixed_monotone (listMonoid Entry) (fun p => [p.1]) test n
    | whole => exact absurd h (by simp [FAtom.kind, Window.isFixed])

variable (L) in
/-- The log's host over a language of a closed stratum. -/
def foldHost (hS : S.Closed) : Host (Record Entry) X (prefixGrowth Entry) S eR eX where
  A := FAtom L
  den := FAtom.den
  kind := FAtom.kind
  det_sound := FAtom.det_sound
  given_sound := FAtom.given_sound hS
  mono_sound := FAtom.mono_sound

/-! ## What the form earns -/

/-- The list monoid's fold of the entries themselves over `[0, n)` is the
    record's first `n` entries. -/
theorem indexedFold_list (w : Record Entry) (n : Nat) :
    indexedFold (listMonoid Entry) (fun p => [p.1]) w 0 n = w.take n := by
  rw [indexedFold_raw (listMonoid Entry) (fun e => [e]), rangeFold_eq_foldAll_slice, foldAll_list]
  simp [slice]

/-- The claim of a test over the whole record, its summary the record
    itself. -/
theorem foldClaim_list (test : Test (List Entry) X) (w : Record Entry) (ξ : X) :
    foldClaim (listMonoid Entry) (fun p => [p.1]) test .whole w ξ ↔ test.eval w ξ := by
  rw [foldClaim_whole_iff, indexedFold_list, List.take_length]

/-- The structure-blind presentation of a claim: the record itself as the
    summary, the claim as a context-reading test, the whole record, raw. -/
def blind (φ : Claim Entry X) : FAtom L := .raw (.world φ) .whole

/-- A blind presentation denotes its claim. -/
theorem blind_den (φ : Claim Entry X) : (blind (L := L) φ).den = φ :=
  funext fun w => funext fun ξ => propext (foldClaim_list (.world φ) w ξ)

/-- **A blind presentation earns the weakest type**: any claim can be
    written, and written without structure it is typed as owing everything. -/
theorem blind_kind (φ : Claim Entry X) :
    (blind (L := L) φ).kind = ⟨false, false, false⟩ := rfl

/-- Pulls a test of an arbitrary fold summary back to a test of the listed
    entries, by folding first: `pull M μ t` reads the summary `t` would
    read, computed from the raw entries rather than from the folded
    carrier. -/
def pull {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) : Test N X → Test (List Entry) X
  | .log p => .log (fun l => p (indexedFold M μ l 0 l.length))
  | .world p => .world (fun l ξ => p (indexedFold M μ l 0 l.length) ξ)

theorem pull_eval {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) (t : Test N X)
    (l : List Entry) (ξ : X) : (pull M μ t).eval l ξ = t.eval (indexedFold M μ l 0 l.length) ξ := by
  cases t <;> rfl

theorem pull_isLog {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) (t : Test N X) :
    (pull M μ t).isLog = t.isLog := by
  cases t <;> rfl

/-- **The carrier is free.** Whatever a raw atom over an arbitrary carrier
    `N` could present — folding by `M`, `μ` and testing the fold by `t` —
    the free-carrier atom `raw (pull M μ t) win` presents again: same
    claim, same calculated type. A carrier, monoid and measure bought `raw`
    nothing it could not already say by folding first; dropping them
    (`FAtom.raw`'s one argument, `Test (List Entry) X`) loses no claim and
    keeps every atom in `Type`. -/
theorem raw_free_same {N : Type} (M : FoldMonoid N) (μ : Entry × Nat → N) (t : Test N X)
    (win : Window) :
    (FAtom.raw (L := L) (pull M μ t) win).den = foldClaim M μ t win ∧
    (FAtom.raw (L := L) (pull M μ t) win).kind = ⟨t.isLog, false, win.isFixed⟩ := by
  refine ⟨?_, by simp [FAtom.kind, pull_isLog]⟩
  funext w ξ
  show foldClaim (listMonoid Entry) (fun p => [p.1]) (pull M μ t) win w ξ = foldClaim M μ t win w ξ
  unfold foldClaim
  rw [pull_eval, indexedFold_list, indexedFold_take]

/-- "Some entry is `e₀`" is "once, the last entry was `e₀`": the
    whole-record existential is ◆ of a point test, and so is typed monotone
    by being written as what it says. -/
theorem exists_is_once_last (e₀ : Entry) :
    once (prefixGrowth Entry) (fun (w : Record Entry) (_ : X) => w.getLast? = some e₀)
      = fun w _ => e₀ ∈ w := by
  funext w ξ; apply propext
  constructor
  · rintro ⟨w₀, hs, h⟩
    obtain ⟨u, rfl⟩ := prefix_star_ext hs
    exact List.mem_append_left u (List.mem_of_getLast? h)
  · intro h
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
    exact ⟨l₁ ++ [e₀], Growth.star.tail (.refl _) ⟨l₂, by simp⟩, by simp⟩

variable (L) in
/-- A language is **complete for the stratum** when every claim of the log
    certifiable given the context is written in it over the whole record,
    with a log test wherever the claim is determined. At the computable
    stratum, `Effective.Language.codeLang` is complete. -/
def Lang.Complete : Prop :=
  ∀ φ : Claim Entry X, CertifiableGiven S eR eX φ →
    ∃ c t, (Determined φ → (L.test c t).isLog = true) ∧
      (FAtom.program c t .whole : FAtom L).den = φ

open Classical in
/-- **No claim is lost.** Given a language complete for the stratum, every
    claim has a presentation whose calculated type is exactly its profile:
    a certifiable one is written in the language, any other raw with a log
    test where it is determined, and a monotone one under ◆. -/
theorem exact_presentation [Nonempty X] (hS : S.Closed) (hL : L.Complete) (φ : Claim Entry X) :
    ∃ t : Term (foldHost L hS), t.den = φ ∧
      Profile.Exact eR eX (prefixGrowth Entry) t.ty φ := by
  -- an atom presenting `φ` over the whole record, exact on D and C
  have atom : ∃ α : FAtom L, α.den = φ ∧ (Determined φ ↔ α.kind.det = true) ∧
      (CertifiableGiven S eR eX φ ↔ α.kind.given = true) ∧ α.kind.mono = false := by
    by_cases hc : CertifiableGiven S eR eX φ
    · obtain ⟨c, t, hdet, hden⟩ := hL φ hc
      exact ⟨.program c t .whole, hden,
        ⟨hdet, fun h => hden ▸ FAtom.det_sound (.program c t .whole) h⟩,
        iff_of_true hc rfl, rfl⟩
    · obtain ⟨ξ₀⟩ := ‹Nonempty X›
      let test : Test (List Entry) X :=
        if Determined φ then .log (fun l => φ l ξ₀) else .world φ
      have hden : (FAtom.raw (L := L) test .whole).den = φ := by
        funext w ξ; apply propext
        show foldClaim (listMonoid Entry) (fun p => [p.1]) test .whole w ξ ↔ φ w ξ
        rw [foldClaim_list]
        by_cases hd : Determined φ
        · simp only [test, if_pos hd, Test.eval]; exact hd w ξ₀ ξ
        · simp only [test, if_neg hd, Test.eval]
      refine ⟨_, hden, ?_, iff_of_false hc (by simp [FAtom.kind]), rfl⟩
      by_cases hd : Determined φ
      · simp [FAtom.kind, test, hd, Test.isLog]
      · simp [FAtom.kind, test, hd, Test.isLog]
  obtain ⟨α, hden, hd, hg, hm0⟩ := atom
  by_cases hm : Monotone (prefixGrowth Entry) φ
  · refine ⟨.once (.atom α), ?_, hd, hg, iff_of_true hm rfl⟩
    show once _ α.den = φ
    rw [hden]; exact once_of_monotone _ hm
  · exact ⟨.atom α, hden, hd, hg, iff_of_false hm (by simpa [Term.ty, foldHost] using hm0)⟩

/-- **A full type denotes an enduring claim.** A term whose calculated type
    is full denotes a claim certifiable from the record alone and monotone
    — the characterization's two conditions — at a closed stratum whose
    verifier predicates combine under `∨` and whose prefix order is
    certifiable. It is `Term.sound` at the full profile, with determination
    and certifiability given the context joined into certifiability from the
    record (`certifiable_iff_det_given_at`). -/
theorem full_endures (hS : S.Closed) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (t : Term (foldHost L hS)) (h : t.ty = Profile.full) :
    Certifiable S eR t.den ∧ Monotone (prefixGrowth Entry) t.den := by
  obtain ⟨hd, hg, hm⟩ := Term.sound hS (certifiableOr_of_decOr S (S.prod eR eX) hS hOr) hG t
  rw [h] at hd hg hm
  exact ⟨(certifiable_iff_det_given_at hS eX).mpr ⟨hd rfl, hg rfl⟩, hm rfl⟩

/-! ## The calculus's own limit: no rule from profiles is exact -/

section NoExactProfileRule

/-- **No rule from the parts' profiles is exact, at any stratum**, for `∧`,
    for `∨` and for `¬` — Composition at the log, the calculus's own
    incompleteness (`Term.ty` computes exactly the `Profile.Exact` triple).
    The witnesses are `Factoring.no_exact_rule`'s:
    the context is `ξ₁`, and the context is `ξ₁` or the record is
    non-empty. They turn on determination and monotonicity alone, so the
    one further thing a stratum must supply is certifiability given the
    context for the two base claims and their combination under `∨` —
    deciding the context against `ξ₁` and its negation, deciding the
    record against emptiness, and `CertifiableOr`.
    `Effective.Profiles.no_exact_profile_rule` is this theorem's instance
    at the computable stratum. -/
theorem no_exact_profile_rule {ξ₁ ξ₂ : X} (hne : ξ₁ ≠ ξ₂) (e : Entry) (hS : S.Closed)
    (hOr : CertifiableOr S (S.prod eR eX)) (hdecEq : S.Dec eX (· = ξ₁))
    (hdecNeq : S.Dec eX (· ≠ ξ₁)) (hdecNE : S.Dec eR (fun w : Record Entry => w ≠ [])) :
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim Entry X),
      Profile.Exact eR eX (prefixGrowth Entry) a φ → Profile.Exact eR eX (prefixGrowth Entry) b ψ →
        Profile.Exact eR eX (prefixGrowth Entry) (f a b) (Claim.and φ ψ)) ∧
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim Entry X),
      Profile.Exact eR eX (prefixGrowth Entry) a φ → Profile.Exact eR eX (prefixGrowth Entry) b ψ →
        Profile.Exact eR eX (prefixGrowth Entry) (f a b) (Claim.or φ ψ)) ∧
    (¬ ∃ f : Profile → Profile, ∀ (a : Profile) (φ : Claim Entry X),
      Profile.Exact eR eX (prefixGrowth Entry) a φ →
        Profile.Exact eR eX (prefixGrowth Entry) (f a) (Claim.not φ)) := by
  let κ : Claim Entry X := fun _ ξ => ξ = ξ₁
  let ν : Claim Entry X := fun w ξ => ξ = ξ₁ ∨ w ≠ []
  have hfR : S.Fn (S.prod (S.prod eR eX) eR) eX (fun p : (Record Entry × X) × Record Entry => p.1.2) :=
    hS.fn_comp hS.fn_snd hS.fn_fst
  have hfX : S.Fn (S.prod (S.prod eR eX) eX) eR (fun p : (Record Entry × X) × X => p.1.1) :=
    hS.fn_comp hS.fn_fst hS.fn_fst
  have hdecκ := hS.dec_comp hdecEq hfR
  have hdecnκ := hS.dec_comp hdecNeq hfR
  have hdecNE' := hS.dec_comp hdecNE hfX
  have hGiven_κ : CertifiableGiven S eR eX κ :=
    ⟨Record Entry, eR, fun p _ => p.2 = ξ₁, hdecκ, fun p _ => ⟨fun h => ⟨p.1, h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hGiven_nκ : CertifiableGiven S eR eX (Claim.not κ) :=
    ⟨Record Entry, eR, fun p _ => p.2 ≠ ξ₁, hdecnκ, fun p _ => ⟨fun h => ⟨p.1, h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hGiven_NE : CertifiableGiven S eR eX (fun w (_ : X) => w ≠ ([] : Record Entry)) :=
    ⟨X, eX, fun p _ => p.1 ≠ ([] : Record Entry), hdecNE', fun p _ => ⟨fun h => ⟨p.2, h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hGiven_ν : CertifiableGiven S eR eX ν :=
    hOr Unit (fun p _ => κ p.1 p.2) (fun p _ => p.1 ≠ ([] : Record Entry)) hGiven_κ hGiven_NE
  have hMono_κ : Monotone (prefixGrowth Entry) κ := fun _ _ _ h _ => h
  have hMono_nκ : Monotone (prefixGrowth Entry) (Claim.not κ) := fun _ _ _ h _ => h
  have hMono_ν : Monotone (prefixGrowth Entry) ν := by
    rintro w _ ξ (h | h) ⟨u, rfl⟩
    · exact Or.inl h
    · exact Or.inr fun h' => h (List.append_eq_nil_iff.mp h').1
  have hκ : Profile.Exact eR eX (prefixGrowth Entry) ⟨false, true, true⟩ κ :=
    ⟨⟨fun h => absurd ((h [] ξ₁ ξ₂).mp rfl) hne.symm, fun h => nomatch h⟩,
      iff_of_true hGiven_κ rfl, iff_of_true hMono_κ rfl⟩
  have hnκ : Profile.Exact eR eX (prefixGrowth Entry) ⟨false, true, true⟩ (Claim.not κ) :=
    ⟨⟨fun h => absurd ((not_determined_iff.mp h) [] ξ₁ ξ₂ |>.mp rfl) hne.symm, fun h => nomatch h⟩,
      iff_of_true hGiven_nκ rfl, iff_of_true hMono_nκ rfl⟩
  have hν : Profile.Exact eR eX (prefixGrowth Entry) ⟨false, true, true⟩ ν :=
    ⟨⟨fun h => absurd ((h [] ξ₁ ξ₂).mp (Or.inl rfl))
        (fun h' => h'.elim hne.symm (fun hne' => hne' rfl)), fun h => nomatch h⟩,
      iff_of_true hGiven_ν rfl, iff_of_true hMono_ν rfl⟩
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · have h1 := hf _ _ κ κ hκ hκ
    have h2 := hf _ _ (Claim.not κ) κ hnκ hκ
    have hd2 : Determined (Claim.and (Claim.not κ) κ) := fun w ξ ξ' => by
      simp [Claim.and, Claim.not, κ]
    have hnd1 : ¬ Determined (Claim.and κ κ) := fun h => by
      have := (h [] ξ₁ ξ₂).mp ⟨rfl, rfl⟩
      exact hne.symm this.1
    exact hnd1 (h1.1.mpr (h2.1.mp hd2))
  · have h1 := hf _ _ κ κ hκ hκ
    have h2 := hf _ _ (Claim.not κ) κ hnκ hκ
    have hd2 : Determined (Claim.or (Claim.not κ) κ) := fun w ξ ξ' => by
      simp only [Claim.or, Claim.not, κ]
      exact ⟨fun _ => Classical.em _ |>.symm, fun _ => Classical.em _ |>.symm⟩
    have hnd1 : ¬ Determined (Claim.or κ κ) := fun h => by
      have := (h [] ξ₁ ξ₂).mp (Or.inl rfl)
      exact this.elim hne.symm hne.symm
    exact hnd1 (h1.1.mpr (h2.1.mp hd2))
  · have h1 := hf _ κ hκ
    have h2 := hf _ ν hν
    have hm1 : Monotone (prefixGrowth Entry) (Claim.not κ) := fun _ _ _ h _ => h
    have hnm2 : ¬ Monotone (prefixGrowth Entry) (Claim.not ν) := fun h => by
      have hbase : Claim.not ν [] ξ₂ := fun hor => hor.elim hne.symm (fun hne' => hne' rfl)
      have := h [] [e] ξ₂ hbase ⟨[e], rfl⟩
      exact this (Or.inr (List.cons_ne_nil e []))
    exact hnm2 (h2.2.2.mpr (h1.2.2.mp hm1))

end NoExactProfileRule

end Log.Calculus
