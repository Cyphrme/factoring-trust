import Effective.Profiles
import Log.PositionalGrammar

/-!
# Effective.PositionalHonest — a term's profile never over-claims

A positional term's kind declares a profile (`Log.PositionalGrammar.
PositionalTerm.profile`): a record read declares determination, a fixed
window monotonicity, a checked term certifiability given the context. This
module states what it means for that declaration to be honest and proves that
an honest term's declaration never says more than its denotation has. A
declaration may say less: a term may ask for more trust than its claim needs,
which is conservative, never dishonest.

## Three signatures

* **The positive signature** (`positiveSignature p φ`): where `p` says
  determined, `φ` is; where it says monotone at the log, `φ` is. It holds of
  every term's denotation at its own profile, for every instantiation of its
  fields (`term_positive_sound`): the record reads ignore the context, and
  the fixed windows cannot see entries appended past their end.
* **The check signature** (`checkSignature p φ`): where `p` says checked, a
  computable checker reading the record decides `φ`. No term structure
  forces this, since the checker is a fact about the measure and the
  finalizer: certifiability is undecidable in general (Rice). So the check
  signature is a proof obligation, carried by the term
  (`HonestPositionalTerm`). A checked world read cannot meet it unless its
  denotation is determined.
* **The given signature** (`givenSignature p φ`): where `p` says checked, a
  computable checker reading the record and the context decides `φ`. This
  is what the cube's middle coordinate asks, so it needs the context
  encoded. A term carrying it is honest given the context (`HonestTermG`):
  every honest record term is (`HonestPositionalTerm.toG`), and so can a
  checked world read be.

`HonestPositionalTerm.no_overclaim` pairs the positive and check signatures
for every honest term, at any context, and `HonestTermG.no_overclaim` the
positive and given ones. Compounds are tagged by the connective rule
(`TaggedG`) over the terms honest given the context, and no compound tag
over-claims (`TaggedG.no_overclaim`).

## Exhibits

A checked term over a window whose claim names a diverging program cannot be
made honest, at a fixed window (`checkedFixed_cannot_overclaim`) or a moving
one (`checkedMoving_cannot_overclaim`): no computable checker decides its
denotation, at any context. The tag is refused, not forced to lie. Whether
an entry lies in a window is an honest checked term (`windowMemberTerm`).
Every profile is realized exactly by a term honest given the context
(`terms_realize_profiles`), so the typing loses no point of the cube.
-/

namespace Effective.PositionalHonest

open Factoring Effective Log Log.QueryProof
open Log.Positional
open Log.PositionalGrammar (PositionalTerm denote positionalMovingClaim
  positionalMovingClaim_flat_iff foldAll_list_id)

variable {Entry Context : Type}

/-! ## The positive signature -/

/-- What a profile asserts of a claim's determination and monotonicity at the
    log: each holds where the profile says so. -/
def positiveSignature (p : Profile) (φ : Claim Entry Context) : Prop :=
  (p.det = true → Determined φ) ∧ (p.mono = true → Monotone (prefixGrowth Entry) φ)

/-- **The positive half.** Every positional term's denotation meets its own
    profile's positive signature, for every instantiation of its fields. The
    fixed record reads close by `positionalWindowClaim_determined` and
    `_monotone`, the fixed world read by the latter at the context-fixed
    measure, and the moving record reads because `positionalMovingClaim`
    ignores the context; the moving world read asserts nothing. -/
theorem term_positive_sound {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : @PositionalTerm Entry Context M Γm V) :
    positiveSignature t.profile (denote Context t) := by
  cases t with
  | checkedFixed μ finalize a b v =>
      exact ⟨fun _ => Log.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
        fun _ => Log.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v⟩
  | uncheckedFixed μ finalize a b v =>
      exact ⟨fun _ => Log.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
        fun _ => Log.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v⟩
  | checkedMoving μ finalize a v => exact ⟨fun _ _ _ _ => Iff.rfl, (fun h => nomatch h)⟩
  | uncheckedMoving μ finalize a v => exact ⟨fun _ _ _ _ => Iff.rfl, (fun h => nomatch h)⟩
  | worldFixed μ finalize a b v =>
      exact ⟨(fun h => nomatch h), fun _ w w' ξ hφ hext =>
        Log.PositionalWindow.positionalWindowClaim_monotone Γm Context
          (fun i e => μ i e ξ) finalize a b v w w' ξ hφ hext⟩
  | worldMoving _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | checkedWorldFixed μ finalize a b v =>
      exact ⟨(fun h => nomatch h), fun _ w w' ξ hφ hext =>
        Log.PositionalWindow.positionalWindowClaim_monotone Γm Context
          (fun i e => μ i e ξ) finalize a b v w w' ξ hφ hext⟩
  | checkedWorldMoving _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-! ## The check signature, and honest terms -/

section Honest

variable [Primcodable Entry]

/-- What a profile asserts of a claim's checker: where it says checked, a
    computable checker reading the record decides the claim. A checked kind
    reads the record, so this is the condition its denotation can meet, at
    any context. -/
def checkSignature (p : Profile) (φ : Claim Entry Context) : Prop :=
  p.given = true → Certifiable computable (inferInstance : Primcodable (Record Entry)) φ

/-- A positional term whose profile meets the check signature at its
    denotation: no term declared checked is honest without a computable
    checker for what it denotes. -/
structure HonestPositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- Its checker, where its kind declares one. -/
  honest : checkSignature term.profile (denote Context term)

/-- **No over-claiming, on all three conditions.** An honest term's profile
    asserts nothing its denotation lacks, at any context: determination and
    monotonicity by `term_positive_sound`, the checker by the term's own
    obligation. A profile's "no" is not required to hold. -/
theorem HonestPositionalTerm.no_overclaim {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    positiveSignature t.term.profile (denote Context t.term) ∧
      checkSignature t.term.profile (denote Context t.term) :=
  ⟨term_positive_sound t.term, t.honest⟩

end Honest

/-! ## Compound tags

A compound is tagged by a profile, whose middle bit is certifiability given
the context: what is owed is what the tag types, and the voucher is defined
only for an encoded context (`Factoring.Owes` takes its encoding). So the
tags are stated at an encoded context. An atom's checker reads the record,
and gives certifiability given the context
(`Effective.Profiles.cert_iff_det_given`). -/

section Tags

variable [Primcodable Entry] [Primcodable Context]

/-- What a profile asserts of a claim's certifiability given the context:
    where it says checked, a computable checker reading the record and the
    context decides the claim. -/
def givenSignature (p : Profile) (φ : Claim Entry Context) : Prop :=
  p.given = true →
    CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) φ

/-- At the computable stratum, a profile holds of a claim exactly when the
    claim meets the profile's positive and given signatures. -/
theorem holds_iff_signature (p : Profile) (φ : Claim Entry Context) :
    Effective.Profiles.Holds p φ ↔ positiveSignature p φ ∧ givenSignature p φ :=
  ⟨fun ⟨hd, hg, hm⟩ => ⟨⟨hd, hm⟩, hg⟩, fun ⟨⟨hd, hm⟩, hg⟩ => ⟨hd, hg, hm⟩⟩

/-- A positional term whose profile meets the given signature at its
    denotation: no term declared checked is honest without a computable
    checker, reading the record and the context, for what it denotes. -/
structure HonestTermG {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- Its checker, where its kind declares one. -/
  honest : givenSignature term.profile (denote Context term)

/-- An honest record-checked term is honest given the context: its checker
    reads the record alone, and so reads the record and the context
    (`Effective.Profiles.cert_iff_det_given`). -/
def HonestPositionalTerm.toG {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    HonestTermG (Entry := Entry) (Context := Context) Γm V where
  term := t.term
  honest := fun hg => (Effective.Profiles.cert_iff_det_given.mp (t.honest hg)).2

/-- **No over-claiming, given the context.** An honest term's profile asserts
    nothing its denotation lacks: determination and monotonicity by
    `term_positive_sound`, the checker by the term's own obligation. -/
theorem HonestTermG.no_overclaim {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestTermG (Entry := Entry) (Context := Context) Γm V) :
    positiveSignature t.term.profile (denote Context t.term) ∧
      givenSignature t.term.profile (denote Context t.term) :=
  ⟨term_positive_sound t.term, t.honest⟩

/-- The connective closure of the honest terms, each compound tagged by the
    rule: an honest term by its own profile, `∧` and `∨` by the meet of their
    parts' tags, `¬` by `Profile.neg`. -/
inductive TaggedG : Profile → Claim Entry Context → Prop where
  | atom {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
      (t : HonestTermG (Entry := Entry) (Context := Context) Γm V) :
      TaggedG t.term.profile (denote Context t.term)
  | and {a b : Profile} {φ ψ : Claim Entry Context} :
      TaggedG a φ → TaggedG b ψ → TaggedG (a.meet b) (Claim.and φ ψ)
  | or {a b : Profile} {φ ψ : Claim Entry Context} :
      TaggedG a φ → TaggedG b ψ → TaggedG (a.meet b) (Claim.or φ ψ)
  | not {a : Profile} {φ : Claim Entry Context} : TaggedG a φ → TaggedG a.neg (Claim.not φ)

/-- **No compound tag over-claims.** Every claim built from honest terms by
    `∧`, `∨` and `¬`, tagged by the rule, meets both signatures of its tag.
    The atoms are `HonestTermG.no_overclaim`; each connective is part 3's
    `Factoring.Profile.Holds.and`, `Profile.Holds.or` or `Profile.Holds.not` at the computable
    stratum, which is closed and meets `CertifiableOr`
    (`Effective.Connectives.computable_certifiableOr`). -/
theorem TaggedG.no_overclaim {p : Profile} {φ : Claim Entry Context} (h : TaggedG p φ) :
    positiveSignature p φ ∧ givenSignature p φ := by
  refine (holds_iff_signature p φ).mp ?_
  induction h with
  | atom t => exact (holds_iff_signature _ _).mpr (HonestTermG.no_overclaim t)
  | and _ _ ha hb => exact Profile.Holds.and computable_closed ha hb
  | or _ _ ha hb => exact Profile.Holds.or Effective.Connectives.computable_certifiableOr ha hb
  | not _ ha => exact Profile.Holds.not ha

end Tags

/-! ## Window membership and divergence, over the list monoid -/

/-- A fixed window read through the list monoid is the window's slice, where
    the window is one. -/
theorem fixedWindow_iff {V : Type} (f : Record Entry → V) (a b : Nat) (v : V) (w : Record Entry)
    (ξ : Context) :
    denote Context (PositionalTerm.checkedFixed (Γm := flat (listMonoid Entry)) (fun _ e' => [e'])
        (fun {_ _} l => f l) a b v) w ξ ↔ a ≤ b ∧ b ≤ w.length ∧ f ((w.take b).drop a) = v := by
  show (∃ (hab : a ≤ b) (hb : b ≤ w.length), f (positionalFold (flat (listMonoid Entry))
      (fun _ e' => [e']) w a b hab hb) = v) ↔ _
  have hf : ∀ (hab : a ≤ b) (hb : b ≤ w.length),
      positionalFold (flat (listMonoid Entry)) (fun _ e' => [e']) w a b hab hb = (w.take b).drop a :=
    fun hab hb => by
      rw [positionalFold_flat (listMonoid Entry) (fun e' => [e']) w hab hb]
      exact foldAll_list_id _
  exact ⟨fun ⟨hab, hb, h⟩ => ⟨hab, hb, hf hab hb ▸ h⟩, fun ⟨hab, hb, h⟩ => ⟨hab, hb, (hf hab hb).symm ▸ h⟩⟩

section Windows

variable [Primcodable Entry]

/-- Whether `e` lies in the window `[a, b)` is computably certifiable: list
    membership of a fixed entry (`Effective.entryMemComputable`) composed
    with the computable slice, beside the computable bounds. -/
theorem member_window_certifiable {X : Type} (e : Entry) (a b : Nat) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w (_ : X) => a ≤ b ∧ b ≤ w.length ∧ e ∈ (w.take b).drop a) := by
  refine ⟨Unit, inferInstance, fun w _ => a ≤ b ∧ b ≤ w.length ∧ e ∈ (w.take b).drop a, ?_,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hAB := ComputablePred.comp (PrimrecPred.computablePred Primrec.nat_le)
    (Computable.pair (Computable.const (α := Record Entry × Unit) a)
      (Computable.const (α := Record Entry × Unit) b))
  have hLen := ComputablePred.comp (PrimrecPred.computablePred Primrec.nat_le)
    (Computable.pair (Computable.const (α := Record Entry × Unit) b)
      ((Primrec.list_length (α := Entry)).to_comp.comp Computable.fst))
  have hTake : Computable (fun p : Record Entry × Unit => p.1.take b) :=
    Computable₂.comp Primrec.list_take.to_comp (Computable.const b) Computable.fst
  have hSlice : Computable (fun p : Record Entry × Unit => ((p.1.take b).drop a, ())) :=
    Computable.pair (Computable₂.comp Primrec.list_drop.to_comp (Computable.const a) hTake)
      (Computable.const ())
  have hMem := ComputablePred.comp (entryMemComputable e) hSlice
  exact ComputablePred.and hAB (ComputablePred.and hLen hMem)

end Windows

section Divergence

variable [Denumerable Entry]

/-- "The window `[0, 1)` holds a diverging entry" is not computably
    certifiable, by the halting problem: on single-entry records it is the
    complement of halting. -/
theorem diverges_window_not_certifiable {X : Type} [Nonempty X] :
    ¬ Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w (_ : X) => 1 ≤ w.length ∧ ∃ e ∈ w.take 1, Effective.NonCertifiable.Diverges e) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq
    (Effective.NonCertifiable.rePred_comp
      (Effective.NonCertifiable.certifiable_rePred h Classical.ofNonempty)
      (Effective.NonCertifiable.singletonRecord_computable (Entry := Entry))) fun c => ?_
  simp [Effective.NonCertifiable.Diverges, Effective.NonCertifiable.entryCode_codeEntry]

end Divergence

/-! ## An honest checked term, and two that cannot be -/

section Exhibits

/-- Whether `e` lies in the window `[a, b)`, as a checked fixed term. -/
def windowMemberTerm [Primcodable Entry] (e : Entry) (a b : Nat) :
    HonestPositionalTerm (Entry := Entry) (Context := Context) (flat (listMonoid Entry)) Prop where
  term := .checkedFixed (fun _ e' => [e']) (fun {_ _} l => e ∈ l) a b True
  honest := fun _ => certifiable_congr
    (fun w ξ => (fixedWindow_iff (fun l => e ∈ l) a b True w ξ).trans
      (by simp only [eq_iff_iff, iff_true]))
    (member_window_certifiable e a b)

variable [Denumerable Entry]

/-- A checked fixed term over "the window `[0, 1)` holds a diverging entry". -/
def checkedFixedAttempt :
    @PositionalTerm Entry Context (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  .checkedFixed (fun _ e' => [e']) (fun {_ _} l => ∃ e ∈ l, Effective.NonCertifiable.Diverges e) 0 1 True

/-- **A checked fixed term cannot over-claim.** `checkedFixedAttempt` is
    declared checked, but no computable checker decides its denotation, at
    any context: no honest term carries it. -/
theorem checkedFixed_cannot_overclaim [Nonempty Context] :
    ¬ checkSignature (Entry := Entry) (Context := Context) (checkedFixedAttempt (Entry := Entry) (Context := Context)).profile
      (denote Context (checkedFixedAttempt (Entry := Entry) (Context := Context))) := fun hs => by
  have hiff : ∀ w ξ, denote Context (checkedFixedAttempt (Entry := Entry) (Context := Context)) w ξ ↔
      1 ≤ w.length ∧ ∃ e ∈ w.take 1, Effective.NonCertifiable.Diverges e := fun w ξ =>
    (fixedWindow_iff (fun l => ∃ e ∈ l, Effective.NonCertifiable.Diverges e) 0 1 True w ξ).trans
      (by simp only [List.drop_zero, eq_iff_iff, iff_true, Nat.zero_le, true_and])
  exact diverges_window_not_certifiable (Entry := Entry) (X := Context)
    (certifiable_congr (fun w ξ => (hiff w ξ).symm) (hs rfl))

/-- A checked moving term over "every entry of the record diverges". -/
def checkedMovingAttempt :
    @PositionalTerm Entry Context (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  .checkedMoving (fun _ e' => [e']) (fun {_ _} l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True

/-- **A checked moving term cannot over-claim.** `checkedMovingAttempt`
    denotes `Effective.NonCertifiable.unsettledClaim`, which no computable
    checker decides, at any context. -/
theorem checkedMoving_cannot_overclaim [Nonempty Context] :
    ¬ checkSignature (Entry := Entry) (Context := Context) (checkedMovingAttempt (Entry := Entry) (Context := Context)).profile
      (denote Context (checkedMovingAttempt (Entry := Entry) (Context := Context))) := fun hs => by
  have hiff : ∀ w ξ, denote Context (checkedMovingAttempt (Entry := Entry) (Context := Context)) w ξ ↔
      Effective.NonCertifiable.unsettledClaim Context w ξ := fun w ξ => by
    rw [show denote Context (checkedMovingAttempt (Entry := Entry) (Context := Context)) w ξ =
        positionalMovingClaim (flat (listMonoid Entry)) Context (fun _ e' => [e'])
          (fun {_ _} l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True w ξ from rfl,
      positionalMovingClaim_flat_iff (listMonoid Entry) (fun e' => [e'])
        (fun l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True, List.drop_zero,
      foldAll_list_id]
    simp only [eq_iff_iff, iff_true, Nat.zero_le, true_and]
    rfl
  exact Effective.NonCertifiable.unsettledClaim_not_certifiable Context
    (certifiable_congr (fun w ξ => (hiff w ξ).symm) (hs rfl))

end Exhibits

/-! ## Every profile is an honest term's

At the computable stratum, over an alphabet that names programs and the
contexts `Bool`, each of the eight kinds is realized by an honest term whose
denotation has exactly the kind's profile, the middle bit included. The
record reads read the window `[0, 1)` or the one-entry record whole: an entry
equal to a fixed one (certifiable) or a diverging one (not certifiable, by
the halting problem). The world reads pair each entry with the context and
read the same window conjoined with "the context is `true`", which loses
determination and keeps the other two bits (`Effective.Profiles.onTrue_exact`).
A world read reads the context only through an entry, so the moving reads
ask for exactly one entry: over the empty record they must agree with the
record read (`Log.PositionalGrammar.denote_context_blind_empty`). -/

section RealizedTerms

open Effective.Profiles (onTrue)

/-- The window `[0, 1)` holds an entry satisfying `P`. -/
private def firstClaim (P : Entry → Prop) : Claim Entry Bool :=
  fun w _ => 1 ≤ w.length ∧ ∃ e ∈ w.take 1, P e

/-- The record is one entry, satisfying `P`. -/
private def oneClaim (P : Entry → Prop) : Claim Entry Bool :=
  fun w _ => w.length = 1 ∧ ∀ e ∈ w, P e

private theorem firstClaim_monotone (P : Entry → Prop) :
    Monotone (prefixGrowth Entry) (firstClaim P) := by
  rintro w _ ξ ⟨h1, e, he, hP⟩ ⟨u, rfl⟩
  exact ⟨by simp; omega, e, by rw [List.take_append_of_le_length h1]; exact he, hP⟩

private theorem oneClaim_not_monotone {P : Entry → Prop} {e : Entry} (hP : P e) :
    ¬ Monotone (prefixGrowth Entry) (oneClaim P) := fun hm => by
  have h := hm [e] [e, e] true ⟨rfl, by simpa using hP⟩ ⟨[e], rfl⟩
  exact absurd h.1 (by simp)

private theorem firstClaim_sat {P : Entry → Prop} {e : Entry} (hP : P e) : ∃ w ξ, firstClaim P w ξ :=
  ⟨[e], true, by simp, e, by simp, hP⟩

private theorem oneClaim_sat {P : Entry → Prop} {e : Entry} (hP : P e) : ∃ w ξ, oneClaim P w ξ :=
  ⟨[e], true, rfl, by simpa using hP⟩

/-- The record read into the list monoid, each entry paired with the
    context, and folded back is the record paired with the context. -/
private theorem foldAll_pair (ξ : Bool) (w : Record Entry) :
    foldAll (listMonoid (Entry × Bool)) (fun e => [(e, ξ)]) w = w.map (·, ξ) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
      show foldAll (listMonoid (Entry × Bool)) (fun e => [(e, ξ)]) ([e] ++ es) = _
      rw [foldAll_append, ih]
      rfl

/-- A record read over `[0, 1)`. -/
private def fixedRead (P : Entry → Prop) (checked : Bool) :
    @PositionalTerm Entry Bool (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  if checked then .checkedFixed (fun _ e' => [e']) (fun {_ _} l => ∃ e ∈ l, P e) 0 1 True
  else .uncheckedFixed (fun _ e' => [e']) (fun {_ _} l => ∃ e ∈ l, P e) 0 1 True

/-- A record read over `[0, now)`. -/
private def movingRead (P : Entry → Prop) (checked : Bool) :
    @PositionalTerm Entry Bool (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  if checked then .checkedMoving (fun _ e' => [e']) (fun {_ _} l => l.length = 1 ∧ ∀ e ∈ l, P e) 0 True
  else .uncheckedMoving (fun _ e' => [e']) (fun {_ _} l => l.length = 1 ∧ ∀ e ∈ l, P e) 0 True

/-- A world read over `[0, 1)`, each entry paired with the context. -/
private def fixedWorld (P : Entry → Prop) (checked : Bool) :
    @PositionalTerm Entry Bool (fun _ _ => List (Entry × Bool)) (flat (listMonoid (Entry × Bool))) Prop :=
  if checked then
    .checkedWorldFixed (fun _ e ξ => [(e, ξ)]) (fun {_ _} l => ∃ p ∈ l, p.2 = true ∧ P p.1) 0 1 True
  else .worldFixed (fun _ e ξ => [(e, ξ)]) (fun {_ _} l => ∃ p ∈ l, p.2 = true ∧ P p.1) 0 1 True

/-- A world read over `[0, now)`, each entry paired with the context. -/
private def movingWorld (P : Entry → Prop) (checked : Bool) :
    @PositionalTerm Entry Bool (fun _ _ => List (Entry × Bool)) (flat (listMonoid (Entry × Bool))) Prop :=
  if checked then
    .checkedWorldMoving (fun _ e ξ => [(e, ξ)])
      (fun {_ _} l => l.length = 1 ∧ ∀ p ∈ l, p.2 = true ∧ P p.1) 0 True
  else .worldMoving (fun _ e ξ => [(e, ξ)])
      (fun {_ _} l => l.length = 1 ∧ ∀ p ∈ l, p.2 = true ∧ P p.1) 0 True

private theorem fixedRead_denote (P : Entry → Prop) (checked : Bool) :
    denote Bool (fixedRead P checked) = firstClaim P := by
  funext w ξ
  have h := fixedWindow_iff (Context := Bool) (fun l => ∃ e ∈ l, P e) 0 1 True w ξ
  cases checked <;>
  · refine propext (h.trans ?_)
    simp [firstClaim]

private theorem movingRead_denote (P : Entry → Prop) (checked : Bool) :
    denote Bool (movingRead P checked) = oneClaim P := by
  funext w ξ
  have h : positionalMovingClaim (flat (listMonoid Entry)) Bool (fun _ e' => [e'])
      (fun {_ _} l => l.length = 1 ∧ ∀ e ∈ l, P e) 0 True w ξ ↔ oneClaim P w ξ := by
    rw [positionalMovingClaim_flat_iff (listMonoid Entry) (fun e' => [e'])
      (fun l => l.length = 1 ∧ ∀ e ∈ l, P e) 0 True, List.drop_zero, foldAll_list_id]
    simp [oneClaim]
  cases checked <;> exact propext h

private theorem fixedWorld_denote (P : Entry → Prop) (checked : Bool) :
    denote Bool (fixedWorld P checked) = onTrue (firstClaim P) := by
  funext w ξ
  have h : Log.PositionalWindow.positionalWindowClaim (flat (listMonoid (Entry × Bool))) Bool (fun _ e => [(e, ξ)])
      (fun {_ _} l => ∃ p ∈ l, p.2 = true ∧ P p.1) 0 1 True w ξ ↔ onTrue (firstClaim P) w ξ := by
    rw [Log.PositionalWindow.positionalWindowClaim_flat_iff (listMonoid (Entry × Bool))
      (fun e => [(e, ξ)]) (fun l => ∃ p ∈ l, p.2 = true ∧ P p.1) (Nat.zero_le 1) True w ξ]
    show (1 ≤ w.length ∧ (∃ p ∈ foldAll (listMonoid (Entry × Bool)) (fun e => [(e, ξ)])
        ((w.take 1).drop 0), p.2 = true ∧ P p.1) = True) ↔ _
    simp only [foldAll_pair, List.drop_zero, List.mem_map, onTrue, firstClaim, eq_iff_iff, iff_true]
    constructor
    · rintro ⟨h1, _, ⟨e, he, rfl⟩, hξ, hP⟩
      exact ⟨hξ, h1, e, he, hP⟩
    · rintro ⟨hξ, h1, e, he, hP⟩
      exact ⟨h1, _, ⟨e, he, rfl⟩, hξ, hP⟩
  cases checked <;> exact propext h

private theorem movingWorld_denote (P : Entry → Prop) (checked : Bool) :
    denote Bool (movingWorld P checked) = onTrue (oneClaim P) := by
  funext w ξ
  have h : positionalMovingClaim (flat (listMonoid (Entry × Bool))) Bool (fun _ e => [(e, ξ)])
      (fun {_ _} l => l.length = 1 ∧ ∀ p ∈ l, p.2 = true ∧ P p.1) 0 True w ξ ↔
        onTrue (oneClaim P) w ξ := by
    rw [positionalMovingClaim_flat_iff (listMonoid (Entry × Bool)) (fun e => [(e, ξ)])
      (fun l => l.length = 1 ∧ ∀ p ∈ l, p.2 = true ∧ P p.1) 0 True, List.drop_zero, foldAll_pair]
    simp only [List.length_map, List.mem_map, onTrue, oneClaim, eq_iff_iff, iff_true,
      Nat.zero_le, true_and]
    constructor
    · rintro ⟨h1, hall⟩
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp h1
      have := hall _ ⟨e, List.mem_singleton_self e, rfl⟩
      exact ⟨this.1, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact this.2⟩
    · rintro ⟨hξ, h1, hall⟩
      exact ⟨h1, fun _ ⟨e, he, hp⟩ => hp ▸ ⟨hξ, hall e he⟩⟩
  cases checked <;> exact propext h

end RealizedTerms

section Realized

variable [Denumerable Entry]

open Effective.NonCertifiable (Diverges)
open Effective.Profiles (Exact onTrue onTrue_exact cert_iff_det_given)

/-- A determined claim's profile, from its certifiability and its
    monotonicity: given the context, certifiability is certifiability. -/
private theorem exact_of_determined {φ : Claim Entry Bool} {g m : Bool} (hd : Determined φ)
    (hc : Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ↔ g = true)
    (hm : Monotone (prefixGrowth Entry) φ ↔ m = true) : Exact ⟨true, g, m⟩ φ :=
  ⟨iff_of_true hd rfl,
    ⟨fun h => hc.mp (cert_iff_det_given.mpr ⟨hd, h⟩), fun h => (cert_iff_det_given.mp (hc.mpr h)).2⟩,
    hm⟩

private theorem firstClaim_member_exact (e₀ : Entry) : Exact ⟨true, true, true⟩ (firstClaim (· = e₀)) :=
  exact_of_determined (fun _ _ _ => Iff.rfl)
    (iff_of_true (certifiable_congr (fun w _ => by simp [firstClaim])
      (member_window_certifiable (X := Bool) e₀ 0 1)) rfl)
    (iff_of_true (firstClaim_monotone _) rfl)

private theorem firstClaim_diverges_exact : Exact ⟨true, false, true⟩ (firstClaim (Diverges (Entry := Entry))) :=
  exact_of_determined (fun _ _ _ => Iff.rfl)
    (iff_of_false (diverges_window_not_certifiable (X := Bool)) Bool.false_ne_true)
    (iff_of_true (firstClaim_monotone _) rfl)

private theorem oneClaim_true_exact : Exact ⟨true, true, false⟩ (oneClaim (fun _ : Entry => True)) := by
  have hc : Certifiable computable (inferInstance : Primcodable (Record Entry))
      (oneClaim (fun _ : Entry => True)) :=
    certifiable_congr (fun w _ => by simp [oneClaim])
      (Effective.Connectives.certifiable_of_computablePred (X := Bool)
        (PrimrecPred.computablePred
          (PrimrecRel.comp Primrec.eq Primrec.list_length (Primrec.const 1))))
  exact exact_of_determined (fun _ _ _ => Iff.rfl) (iff_of_true hc rfl)
    (iff_of_false (oneClaim_not_monotone (e := Denumerable.ofNat Entry 0) trivial) Bool.false_ne_true)

/-- On one-entry records "the record is one diverging entry" is the
    complement of halting, so no computable checker decides it. -/
private theorem oneClaim_diverges_not_certifiable :
    ¬ Certifiable computable (inferInstance : Primcodable (Record Entry))
      (oneClaim (Diverges (Entry := Entry))) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq
    (Effective.NonCertifiable.rePred_comp (Effective.NonCertifiable.certifiable_rePred h true)
      (Effective.NonCertifiable.singletonRecord_computable (Entry := Entry))) fun c => ?_
  simp [oneClaim, Diverges, Effective.NonCertifiable.entryCode_codeEntry]

private theorem oneClaim_diverges_exact : Exact ⟨true, false, false⟩ (oneClaim (Diverges (Entry := Entry))) := by
  obtain ⟨e, he⟩ := Effective.Profiles.exists_diverges (Entry := Entry)
  exact exact_of_determined (fun _ _ _ => Iff.rfl)
    (iff_of_false oneClaim_diverges_not_certifiable Bool.false_ne_true)
    (iff_of_false (oneClaim_not_monotone he) Bool.false_ne_true)

/-- A term of kind `p` whose denotation has exactly `p` is honest given the
    context: its checker is its exactness's middle bit. -/
private theorem realize {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type} (p : Profile)
    (t : @PositionalTerm Entry Bool M Γm V) (hp : t.profile = p)
    (hE : Exact p (denote Bool t)) :
    ∃ (M : Nat → Nat → Type) (Γm : PositionalMonoid M) (V : Type)
      (t : HonestTermG (Entry := Entry) (Context := Bool) Γm V),
      t.term.profile = p ∧ Exact p (denote Bool t.term) :=
  ⟨M, Γm, V, ⟨t, fun hg => (hE.2.1.mpr (hp ▸ hg))⟩, hp, hE⟩

/-- **Every profile is realized exactly by an honest term.** -/
theorem terms_realize_profiles (p : Profile) :
    ∃ (M : Nat → Nat → Type) (Γm : PositionalMonoid M) (V : Type)
      (t : HonestTermG (Entry := Entry) (Context := Bool) Γm V),
      t.term.profile = p ∧ Effective.Profiles.Exact p (denote Bool t.term) := by
  have e₀ : Entry := Denumerable.ofNat Entry 0
  obtain ⟨eD, hD⟩ := Effective.Profiles.exists_diverges (Entry := Entry)
  obtain ⟨d, g, m⟩ := p
  cases d <;> cases g <;> cases m
  · exact realize _ (movingWorld Diverges false) rfl (by
      rw [movingWorld_denote]; exact onTrue_exact oneClaim_diverges_exact (oneClaim_sat hD))
  · exact realize _ (fixedWorld Diverges false) rfl (by
      rw [fixedWorld_denote]; exact onTrue_exact firstClaim_diverges_exact (firstClaim_sat hD))
  · exact realize _ (movingWorld (fun _ => True) true) rfl (by
      rw [movingWorld_denote]
      exact onTrue_exact oneClaim_true_exact (oneClaim_sat (e := e₀) trivial))
  · exact realize _ (fixedWorld (· = e₀) true) rfl (by
      rw [fixedWorld_denote]
      exact onTrue_exact (firstClaim_member_exact e₀) (firstClaim_sat (e := e₀) rfl))
  · exact realize _ (movingRead Diverges false) rfl (by
      rw [movingRead_denote]; exact oneClaim_diverges_exact)
  · exact realize _ (fixedRead Diverges false) rfl (by
      rw [fixedRead_denote]; exact firstClaim_diverges_exact)
  · exact realize _ (movingRead (fun _ => True) true) rfl (by
      rw [movingRead_denote]; exact oneClaim_true_exact)
  · exact realize _ (fixedRead (· = e₀) true) rfl (by
      rw [fixedRead_denote]; exact firstClaim_member_exact e₀)

end Realized

end Effective.PositionalHonest

open Factoring

/-! ## Instances at `Entry := ℕ`, `Context := Bool` -/

/-- A checked term over window membership carries its checker: its
    denotation is computably certifiable. -/
example :
    Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
      (Log.PositionalGrammar.denote Bool
        (Effective.PositionalHonest.windowMemberTerm (Entry := ℕ) (Context := Bool) 3 0 2).term) :=
  (Effective.PositionalHonest.windowMemberTerm (Entry := ℕ) (Context := Bool) 3 0 2).honest rfl

/-- A checked term over a diverging entry cannot carry one, so the checked
    and unchecked kinds are not interchangeable. -/
example :
    ¬ Effective.PositionalHonest.checkSignature (Entry := ℕ) (Context := Bool)
      (Effective.PositionalHonest.checkedFixedAttempt (Entry := ℕ) (Context := Bool)).profile
      (Log.PositionalGrammar.denote Bool
        (Effective.PositionalHonest.checkedFixedAttempt (Entry := ℕ) (Context := Bool))) :=
  Effective.PositionalHonest.checkedFixed_cannot_overclaim

/-- A compound tag: membership of `3` in the window `[0, 2)` conjoined with
    the negation of membership of `5`, tagged by the rule (the meet of the
    top profile and `Profile.neg` of it), meets its tag. -/
example :=
  Effective.PositionalHonest.TaggedG.no_overclaim
    (Effective.PositionalHonest.TaggedG.and
      (.atom (Effective.PositionalHonest.windowMemberTerm (Entry := ℕ) (Context := Bool) 3 0 2).toG)
      (.not (.atom
        (Effective.PositionalHonest.windowMemberTerm (Entry := ℕ) (Context := Bool) 5 0 2).toG)))
