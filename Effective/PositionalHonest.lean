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

## Two signatures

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
  (`HonestPositionalTerm`).

`HonestPositionalTerm.no_overclaim` pairs the two for every honest term, at
any context. Compounds are tagged by the connective rule (`TaggedG`) at an
encoded context, where a tag's middle bit is certifiability given the
context (`givenSignature`), and no compound tag over-claims
(`TaggedG.no_overclaim`).

## Exhibits

A checked term over a window whose claim names a diverging program cannot be
made honest, at a fixed window (`checkedFixed_cannot_overclaim`) or a moving
one (`checkedMoving_cannot_overclaim`): no computable checker decides its
denotation, at any context. The tag is refused, not forced to lie. Whether
an entry lies in a window is an honest checked term (`windowMemberTerm`).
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
    `Factoring.holdsG_and`, `holdsG_or` or `holdsG_not` at the computable
    stratum, which is closed and meets `CertifiableOr`
    (`Effective.Connectives.computable_certifiableOr`). -/
theorem TaggedG.no_overclaim {p : Profile} {φ : Claim Entry Context} (h : TaggedG p φ) :
    positiveSignature p φ ∧ givenSignature p φ := by
  refine (holds_iff_signature p φ).mp ?_
  induction h with
  | atom t => exact (holds_iff_signature _ _).mpr (HonestTermG.no_overclaim t)
  | and _ _ ha hb => exact holdsG_and computable_closed ha hb
  | or _ _ ha hb => exact holdsG_or Effective.Connectives.computable_certifiableOr ha hb
  | not _ ha => exact holdsG_not ha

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

section Realized

variable [Denumerable Entry]

/-- **Every profile is realized exactly by an honest term.** -/
theorem terms_realize_profiles (p : Profile) :
    ∃ (M : Nat → Nat → Type) (Γm : PositionalMonoid M) (V : Type)
      (t : HonestTermG (Entry := Entry) (Context := Bool) Γm V),
      t.term.profile = p ∧ Effective.Profiles.Exact p (denote Bool t.term) := by
  sorry

end Realized

end Effective.PositionalHonest
