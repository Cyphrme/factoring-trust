import Effective.NonCertifiable
import Effective.NormalForm
import Effective.Profiles
import Log.Calculus

/-!
# Effective.Language — a language of the computable stratum

**Rank: structures (3), the computable stratum.** It reads the maps'
calculus (`Core.Maps.Calculus`: terms typed from their atoms' form, sound,
the ◆ rule best), the log's fold host (`Log.Calculus`) and the cube
(`Effective.Profiles`), and contributes the calculus's image at the
computable stratum: a deep-embedded language, a complete one at which every
claim is typed exactly, the class equation, and the forcing of the typing
(`typing_least`, `atom_form_best`, `owesNothing_forced`). The class equation
and the forcing are theorems; the completeness of `codeLang` is a
realization of the exactness of the typing.

`Log.Calculus` reads the C bit off an atom's form: an atom written in the
stratum's language (`Log.Calculus.Lang`) earns it, and the language proves
once that its folds are maps of the stratum and its tests verifier
predicates. The interface alone does not make "written in the language" a
matter of form, since a language's codes could carry proofs; a
deep-embedded language does. This module gives one at the computable
stratum (`lang`): its codes are an inductive syntax with an interpreter,
and carry no proofs.

* **Folds** (`Fold`): `last`, the last entry, if any (a last-wins monoid on
  `Option Entry`), and `count e`, how many entries are `e` (addition on
  `Nat`, `Log.countMonoid`). Each fold reads its entries without their index.
* **Tests**: equality of the summary with a value of its carrier, a test
  of the summary alone, with no certificate (`Unit`).

Its two theorems are proved once, by cases on the codes: every fold is
primitive recursive, a left fold of a primitive recursive combine over
the record (`fold_primrec`), so `Computable` (`lang`'s `fold_fn`); and
equality on a `Primcodable` carrier is primitive recursive (`test_dec`).

It presents few claims. A complete language (`codeLang`) takes the
identity fold and, for tests, partial recursive programs run for as many
steps as the certificate gives, so that every claim certifiable given the
context is a program atom (`codeLang_complete`), and the calculus's
`exact_presentation` holds at this stratum non-vacuously
(`exact_presentation_computable`). The terms typed full are then exactly the
claims certifiable from the record and monotone (`class_equation`), and at a
commitment the stratum computes and decides, exactly the enduring claims
(`class_equation_verifiable`); a closing check that reads only the
calculated type and is sound can therefore pass nothing short of full
(`owesNothing_forced`). At entries `ℕ ⊕ ℕ` and contexts `Bool × Bool` the
typing is forced: rules sound on every claim induce a typing no higher than
the calculated type (`typing_least`, `typing_least_eq`), and a type read off
an atom's form and sound is no higher than the form's (`atom_form_best`).

The forcing of the typing needs, for each of the eight forms an atom can
take, an atom of that form whose claim has exactly the form's calculated
type. The complete language supplies the ones written in it; the raw ones
are built on the halting problem (`stuckFirst`, `stuckLast`, `bitOrStuck`,
`alwaysTrue`, and the program atoms of `program_whole` and `program_bit`).

Two examples are written in it, and their types are calculated, not
proved: "some entry is `e₀`" is ◆ of the last entry's
being `e₀` over the whole record (`someEntry`, `someEntry_den`), typed
full (`someEntry_ty`); and the count of `e` over the first `n` entries
being `k` is a fixed window, typed full (`windowCount_ty`).
-/

namespace Effective.Language

open Factoring Log Log.Indexed Log.Calculus

variable {Entry X : Type}

/-! ## The syntax and its interpreter -/

/-- The fold codes: the last entry, or the count of one entry. -/
inductive Fold (Entry : Type) where
  | last
  | count (e : Entry)

/-- Each fold's carrier. -/
def Fold.N : Fold Entry → Type
  | .last => Option Entry
  | .count _ => Nat

/-- The last-wins monoid on `Option Entry`: the right summary wins when it
    has an entry. -/
def lastMonoid (Entry : Type) : FoldMonoid (Option Entry) where
  op a b := b.or a
  e := none
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  id_left a := by cases a <;> rfl
  id_right _ := rfl

/-- Each fold's monoid. -/
def Fold.M : (c : Fold Entry) → FoldMonoid c.N
  | .last => lastMonoid Entry
  | .count _ => countMonoid

/-- Each fold's measure of an indexed entry; neither reads the index. -/
def Fold.measure [DecidableEq Entry] : (c : Fold Entry) → Entry × Nat → c.N
  | .last => fun p => some p.1
  | .count e => fun p => (if p.1 = e then 1 else 0 : Nat)

/-- The last-entry fold reads the last entry. -/
theorem indexedFold_last (w : List Entry) :
    indexedFold (lastMonoid Entry) (fun p => some p.1) w 0 w.length = w.getLast? := by
  rw [indexedFold_whole (lastMonoid Entry) some]
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x _ =>
    rw [foldAll_append, foldAll_singleton]
    simp [lastMonoid]

variable [Primcodable Entry]

/-- Each carrier's encoding. -/
@[reducible] def Fold.enc : (c : Fold Entry) → Primcodable c.N
  | .last => inferInstanceAs (Primcodable (Option Entry))
  | .count _ => inferInstanceAs (Primcodable Nat)

/-! ## The language's two theorems -/

/-- A fold whose combine and measure are primitive recursive is primitive
    recursive. -/
theorem fold_primrec {N : Type} [Primcodable N] (M : FoldMonoid N) {f : Entry → N}
    (hop : Primrec₂ M.op) (hf : Primrec f) :
    Primrec (fun w : List Entry => indexedFold M (fun p => f p.1) w 0 w.length) :=
  (Primrec.list_foldl (σ := N) Primrec.id (Primrec.const M.e)
      (hop.comp (Primrec.fst.comp Primrec.snd) (hf.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    fun w => (indexedFold_whole M f w).symm

/-- **Every coded test is primitive recursive**: equality of the summary
    with a value of a `Primcodable` carrier, the certificate and the context
    unread. -/
theorem Fold.test_primrec [Primcodable X] (c : Fold Entry) (v : c.N) :
    @PrimrecPred _ (@Primcodable.prod _ _ (@Primcodable.prod _ _ c.enc _) _)
      (fun p : (c.N × Unit) × X => p.1.1 = v) :=
  letI := c.enc
  Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const v)

section Small

variable [DecidableEq Entry]

/-- **Every coded fold is primitive recursive**, by cases on the code. -/
theorem Fold.primrec : (c : Fold Entry) →
    @Primrec _ _ _ c.enc (fun w => indexedFold c.M c.measure w 0 w.length)
  | .last => fold_primrec (lastMonoid Entry)
      ((Primrec.option_orElse.comp Primrec.snd Primrec.fst).of_eq fun p => by
        cases p.2 <;> rfl)
      Primrec.option_some
  | .count e => fold_primrec countMonoid Primrec.nat_add
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const e)) (Primrec.const 1)
        (Primrec.const 0))

variable [Primcodable X]

/-- **The language of the computable stratum**: the fold codes, equality
    tests, and the two theorems proved once over the codes. -/
def lang : Lang Entry X (S := computable) (inferInstance : Primcodable (Record Entry))
    (inferInstance : Primcodable X) where
  Code := Fold Entry
  N := Fold.N
  eN := Fold.enc
  M := Fold.M
  measure := Fold.measure
  TCode := Fold.N
  W _ _ := Unit
  eW _ _ := inferInstance
  test _ v := .log (·.1 = v)
  fold_fn c := letI := c.enc; (Fold.primrec c).to_comp
  test_dec c v := letI := c.enc; (Fold.test_primrec (X := X) c v).computablePred
  take_fn n := (Primrec.list_take.comp (Primrec.const n) Primrec.id).to_comp
  len_dec n := (Primrec.nat_le.comp (Primrec.const n) Primrec.list_length).computablePred

/-! ## The running examples -/

/-- "Some entry is `e₀`", written in the language: ◆ of the last entry's
    being `e₀`, over the whole record. -/
def someEntry (e₀ : Entry) : Term (foldHost (lang (Entry := Entry) (X := X)) computable_closed) :=
  .once (.atom (.program (Fold.last : Fold Entry) (some e₀ : Option Entry) .whole))

/-- It denotes presence: `e₀` is an entry of the record. -/
theorem someEntry_den (e₀ : Entry) : (someEntry (X := X) e₀).den = fun w _ => e₀ ∈ w := by
  rw [← exists_is_once_last e₀]
  show once _ (fun w ξ => ∃ k : Unit,
    foldClaim (lastMonoid Entry) (fun p => some p.1) ((Test.log (·.1 = some e₀)).at k) .whole w ξ) = _
  congr 1
  funext w ξ
  refine propext ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨(), ?_⟩⟩ <;>
    simp only [foldClaim_whole_iff, Test.eval, indexedFold_last] at h ⊢ <;> exact h

/-- Its calculated type is full: it denotes an enduring claim, by form. -/
theorem someEntry_ty (e₀ : Entry) : (someEntry (X := X) e₀).ty = Profile.full := rfl

/-- The count of `e` over the first `n` entries is `k`, written in the
    language over a fixed window; its calculated type is full. -/
theorem windowCount_ty (e : Entry) (n k : Nat) :
    (Term.atom (H := foldHost (lang (Entry := Entry) (X := X)) computable_closed)
      (.program (Fold.count e) (k : Nat) (.fixed n))).ty = Profile.full := rfl

end Small

/-! ## A complete language

`lang` presents few claims: its tests are equalities. A language complete
for the stratum (`Log.Calculus.Lang.Complete`) must present every claim
certifiable given the context, every Σ⁰₁ claim of the record and the
context, and at this stratum one does (`codeLang`). Its one fold is the
identity, folding the record to itself; its tests are partial recursive
programs (`Nat.Partrec.Code`), run on the encoding of the record alone (a
log test) or of the record and the context (a world test) for as many steps
as the certificate gives (`Code.evaln`, primitive recursive). A program atom
then says the program halts on the record, and every Σ⁰₁ claim is the
halting set of some program (`rePred_code`, through Mathlib's
`Code.exists_code`), so every certifiable claim is presented, with a log
test wherever it is determined (`codeLang_complete`). The calculus loses no
claim at this stratum (`exact_presentation_computable`). -/

open Nat.Partrec (Code)

/-- A program halts on an input exactly when some step count suffices. -/
theorem exists_evaln_iff (e : Code) (n : ℕ) :
    (∃ k, (Code.evaln k e n).isSome = true) ↔ (Code.eval e n).Dom := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
    exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩

/-- **A recursively enumerable predicate is a program's halting set**, read
    on its argument's encoding. -/
theorem rePred_code {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ e : Code, ∀ a, p a ↔ ∃ k, (Code.evaln k e (Encodable.encode a)).isSome = true := by
  obtain ⟨e, he⟩ := Code.exists_code.1 hp
  refine ⟨e, fun a => ?_⟩
  rw [exists_evaln_iff, he]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

/-- A step-bounded run of a program on a primitive recursive input is a
    primitive recursive predicate of its argument. -/
theorem evaln_primrecPred {α : Type} [Primcodable α] (e : Code) {k : α → ℕ} {n : α → ℕ}
    (hk : Primrec k) (hn : Primrec n) :
    PrimrecPred (fun a => (Code.evaln (k a) e (n a)).isSome = true) :=
  Primrec.eq.comp (Primrec.option_isSome.comp
    (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair hk (Primrec.const e)) hn)))
    (Primrec.const true)

variable [Primcodable X]

/-- **A complete language of the computable stratum.** One fold, the
    identity; a test is a program, run on the record (`Sum.inl`, a log
    test) or on the record and the context (`Sum.inr`), and its certificate
    is a step count within which the program halts. -/
def codeLang : Lang Entry X (S := computable) (inferInstance : Primcodable (Record Entry))
    (inferInstance : Primcodable X) where
  Code := Unit
  N _ := Record Entry
  eN _ := inferInstance
  M _ := listMonoid Entry
  measure _ p := [p.1]
  TCode _ := Code ⊕ Code
  W _ _ := ℕ
  eW _ _ := inferInstance
  test _
    | .inl e => .log (fun q => (Code.evaln q.2 e (Encodable.encode q.1)).isSome = true)
    | .inr e => .world (fun q ξ => (Code.evaln q.2 e (Encodable.encode (q.1, ξ))).isSome = true)
  fold_fn _ := Computable.id.of_eq fun w => by rw [indexedFold_list, List.take_length]; rfl
  test_dec _
    | .inl e => (evaln_primrecPred e (Primrec.snd.comp Primrec.fst)
        (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).computablePred
    | .inr e => (evaln_primrecPred e (Primrec.snd.comp Primrec.fst)
        (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))).computablePred
  take_fn n := (Primrec.list_take.comp (Primrec.const n) Primrec.id).to_comp
  len_dec n := (Primrec.nat_le.comp (Primrec.const n) Primrec.list_length).computablePred

/-- **`codeLang` is complete**: every claim certifiable given the context is
    a program atom over the whole record, its program halting exactly on
    the claim's instances, with a log test where the claim is determined. -/
theorem codeLang_complete [Nonempty X] : (codeLang (Entry := Entry) (X := X)).Complete := by
  intro φ hφ
  by_cases hd : Determined φ
  · obtain ⟨ξ₀⟩ := ‹Nonempty X›
    have hc : Certifiable computable (inferInstance : Primcodable (Record Entry)) φ :=
      (certifiable_iff_det_given_at computable_closed _).mpr ⟨hd, hφ⟩
    obtain ⟨e, he⟩ := rePred_code (NonCertifiable.certifiable_rePred hc ξ₀)
    refine ⟨(), .inl e, fun _ => rfl, funext fun w => funext fun ξ => propext ?_⟩
    show (∃ k, foldClaim (listMonoid Entry) (fun p => [p.1]) (Test.at _ k) .whole w ξ) ↔ φ w ξ
    simp only [foldClaim_list, Test.eval]
    exact (he w).symm.trans (hd w ξ₀ ξ)
  · obtain ⟨e, he⟩ := rePred_code (NonCertifiable.certifiable_rePred hφ ())
    refine ⟨(), .inr e, fun h => absurd h hd, funext fun w => funext fun ξ => propext ?_⟩
    show (∃ k, foldClaim (listMonoid Entry) (fun p => [p.1]) (Test.at _ k) .whole w ξ) ↔ φ w ξ
    simp only [foldClaim_list, Test.eval]
    exact (he (w, ξ)).symm

/-- **No claim is lost at the computable stratum**: `exact_presentation` at
    the complete language `codeLang`. Every claim of the log has a
    presentation whose calculated type is exactly its profile. -/
theorem exact_presentation_computable [Nonempty X] (φ : Claim Entry X) :
    ∃ t : Term (foldHost (codeLang (Entry := Entry) (X := X)) computable_closed), t.den = φ ∧
      Profile.Exact (S := computable) (inferInstance : Primcodable (Record Entry))
        (inferInstance : Primcodable X)
        (prefixGrowth Entry) t.ty φ :=
  exact_presentation computable_closed codeLang_complete φ

/-- **A sound closing check read off the calculated type owes nothing.**
    Let `c` be a closing check reading only the calculated type — sound
    whenever it passes a term, in that the term's claim is then certifiable
    and monotone, the characterization's two conditions. Since every
    profile is the exact calculated type of some presentation
    (`exact_presentation_computable` with `Effective.Profiles.cube_realized`,
    which fixes the context to `Bool` and asks only a countably infinite
    alphabet — `cube_realized`'s `[Denumerable Entry]`, every such type
    equivalent to `ℕ`), a `c` passing any profile short of full would pass a term
    whose claim fails a condition `c` cannot see: the only sound such check
    is owing nothing. -/
theorem owesNothing_forced (c : Profile → Bool)
    (hc : ∀ t : Term (foldHost (codeLang (Entry := ℕ) (X := Bool)) computable_closed),
      c t.ty = true → Certifiable computable (inferInstance : Primcodable (Record ℕ)) t.den ∧
        Monotone (prefixGrowth ℕ) t.den)
    {p : Profile} (hp : c p = true) : p = Profile.full := by
  obtain ⟨φ, hφ⟩ := Effective.Profiles.cube_realized (Entry := ℕ) p
  obtain ⟨t, hden, hty⟩ := exact_presentation_computable (Entry := ℕ) (X := Bool) φ
  have hpty : t.ty = p := Effective.Profiles.Exact.unique hty hφ
  obtain ⟨hcert, hmono⟩ := hc t (hpty ▸ hp)
  rw [hden] at hcert hmono
  obtain ⟨hdet, hgiven⟩ := Effective.Profiles.cert_iff_det_given.mp hcert
  obtain ⟨hd, hg, hm⟩ := hφ
  obtain ⟨d, g, m⟩ := p
  obtain rfl := hd.mp hdet
  obtain rfl := hg.mp hgiven
  obtain rfl := hm.mp hmono
  rfl

/-! ### The class equation

The calculus is an instance of the characterization, and exactly so. The
terms typed full (`Profile.full`: determined, given, monotone) over the
complete language `codeLang` write exactly the claims that are certifiable
from the record and monotone, the two conditions of the characterization.
The inclusion `⊆` is soundness: a term typed full writes a claim that
endures (`Log.Calculus.full_endures`). The inclusion `⊇` is the complete
language's exact presentation (`exact_presentation_computable`): a
certifiable, monotone claim has a presentation whose calculated type is its
profile, and certifiability splits into determination and givenness
(`Effective.Profiles.cert_iff_det_given`), so that profile is full. At a
commitment the stratum computes and whose extension check it decides, those
conditions are exactly what makes a claim enduring
(`Factoring.characterization`), so the terms typed full are exactly the
enduring claims. -/

/-- **The class equation.** At the computable stratum over the log, the
    claims written by terms typed full are exactly the claims certifiable
    from the record and monotone. -/
theorem class_equation [Nonempty X] (φ : Claim Entry X) :
    (∃ t : Term (foldHost (codeLang (Entry := Entry) (X := X)) computable_closed),
        t.ty = Profile.full ∧ t.den = φ) ↔
      Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ∧
        Monotone (prefixGrowth Entry) φ := by
  constructor
  · rintro ⟨t, hfull, rfl⟩
    exact full_endures computable_closed Connectives.computable_decOr
      NormalForm.prefix_graph_certifiable t hfull
  · rintro ⟨hc, hm⟩
    obtain ⟨hd, hg⟩ := Profiles.cert_iff_det_given.mp hc
    obtain ⟨t, hden, hD, hG, hM⟩ := exact_presentation_computable (Entry := Entry) φ
    refine ⟨t, ?_, hden⟩
    have h1 := hD.mp hd
    have h2 := hG.mp hg
    have h3 := hM.mp hm
    cases hty : t.ty
    simp_all

/-- **The class equation with the characterization.** At any commitment
    whose map the stratum computes and whose extension check it decides,
    the claims written by terms typed full are exactly the enduring
    claims. -/
theorem class_equation_verifiable [Nonempty X] {Comm : Type} [Primcodable Comm]
    (Γ : Commitment (prefixGrowth Entry) Comm) (eπ : computable.Enc Γ.VCProof)
    (hC : computable.Fn (inferInstance : Primcodable (Record Entry))
      (inferInstance : Primcodable Comm) Γ.C)
    (hVC : computable.Dec (computable.prod inferInstance (computable.prod inferInstance eπ))
      (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : Claim Entry X) :
    (∃ t : Term (foldHost (codeLang (Entry := Entry) (X := X)) computable_closed),
        t.ty = Profile.full ∧ t.den = φ) ↔
      Verifiable computable (inferInstance : Primcodable Comm) Γ.C (prefixGrowth Entry).grow φ :=
  (class_equation φ).trans (Factoring.characterization computable_closed Γ eπ hC hVC φ).symm

/-! ### The typing is forced

At one instance — the computable stratum, entries `ℕ ⊕ ℕ`, contexts
`Bool × Bool`, the complete language `codeLang` — the calculated type is the
best typing that reads only a term's shape and is sound. Two statements
carry it. `typing_least` holds the atom types fixed: any choice of one rule
per former (`Term.foldTy`), each sound on every claim, types every term at
most as high as `Term.ty`, which is itself such a typing
(`Factoring.Term.ty_eq_foldTy`, sound by `Factoring.Term.sound`). And
`atom_form_best` closes the atom clause: any type read off an atom's form
alone (`Log.Calculus.Form`) and sound on every atom is at most the form's
calculated type (`Log.Calculus.FAtom.kindOf`). -/

/-- The host the typing is forced at: the complete language `codeLang` over
    entries `ℕ ⊕ ℕ` and contexts `Bool × Bool`, at the computable stratum. -/
abbrev forcedHost :=
  foldHost (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) computable_closed

/-- **The calculated type bounds every sound compositional typing.** Choose
    a rule for each former, each sound on every claim of `ℕ ⊕ ℕ` and
    `Bool × Bool` at the computable stratum; the typing they induce with the
    atoms' own types (`Term.foldTy`) types every term at most as high as
    `Term.ty`.

    By induction on the term. At a leaf the two agree. At `∧`, `∨` and `¬`
    a rule sound on every claim is sound on claims of exact profile, so it
    is below the meet, the meet and `Profile.neg`
    (`Effective.Profiles.sound_rules_below`); these are monotone, so the
    induction hypothesis carries through. At ◆ the rule is below
    `⟨d, g, true⟩` (`Effective.Profiles.once_rule_best_computable`, at
    `Bool × Bool` by `Effective.Profiles.cube_realized_pair`), again
    monotone. -/
theorem typing_least (rAnd rOr : Profile → Profile → Profile)
    (rNot rOnce : Profile → Profile)
    (hAnd : ∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds b ψ →
        Profiles.Holds (rAnd a b) (Claim.and φ ψ))
    (hOr : ∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds b ψ →
        Profiles.Holds (rOr a b) (Claim.or φ ψ))
    (hNot : ∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds (rNot a) (Claim.not φ))
    (hOnce : ∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ →
        Profiles.Holds (rOnce a) (once (prefixGrowth (ℕ ⊕ ℕ)) φ)) :
    ∀ t : Term forcedHost,
      (Term.foldTy FAtom.kind rAnd rOr rNot rOnce t).le t.ty := by
  have le_trans : ∀ {a b c : Profile}, a.le b → b.le c → a.le c :=
    fun ha hb => ⟨fun h => hb.1 (ha.1 h), fun h => hb.2.1 (ha.2.1 h),
      fun h => hb.2.2 (ha.2.2 h)⟩
  have meet_le : ∀ {a a' b b' : Profile}, a.le a' → b.le b' →
      (a.meet b).le (a'.meet b') := fun ha hb => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [Profile.meet, Bool.and_eq_true] at h ⊢
    · exact ⟨ha.1 h.1, hb.1 h.2⟩
    · exact ⟨ha.2.1 h.1, hb.2.1 h.2⟩
    · exact ⟨ha.2.2 h.1, hb.2.2 h.2⟩
  have toHolds : ∀ {p : Profile} {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)},
      Profiles.Exact p φ → Profiles.Holds p φ :=
    fun he => ⟨he.1.mpr, he.2.1.mpr, he.2.2.mpr⟩
  obtain ⟨hA, hO, hN⟩ := Profiles.sound_rules_below
  intro t
  induction t with
  | atom a => exact ⟨id, id, id⟩
  | and t u iht ihu =>
    exact le_trans
      (hA rAnd
        (fun a b φ ψ ha hb => hAnd a b φ ψ (toHolds ha) (toHolds hb)) _ _)
      (meet_le iht ihu)
  | or t u iht ihu =>
    exact le_trans
      (hO rOr
        (fun a b φ ψ ha hb => hOr a b φ ψ (toHolds ha) (toHolds hb)) _ _)
      (meet_le iht ihu)
  | not t ih =>
    exact le_trans (hN rNot (fun a φ ha => hNot a φ (toHolds ha)) _)
      ⟨ih.1, fun h => by simp [Profile.neg] at h,
        fun h => by simp [Profile.neg] at h⟩
  | once t ih =>
    exact le_trans (Profiles.once_rule_best_computable rOnce hOnce _)
      ⟨ih.1, ih.2.1, id⟩

/-- **A sound compositional typing at least as precise as the calculated
    type is the calculated type.** If the rules of `typing_least` also type
    every term at least as high as `Term.ty`, the two typings agree on every
    term: `typing_least` and the antisymmetry of the coordinatewise order. -/
theorem typing_least_eq (rAnd rOr : Profile → Profile → Profile)
    (rNot rOnce : Profile → Profile)
    (hAnd : ∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds b ψ →
        Profiles.Holds (rAnd a b) (Claim.and φ ψ))
    (hOr : ∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds b ψ →
        Profiles.Holds (rOr a b) (Claim.or φ ψ))
    (hNot : ∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ → Profiles.Holds (rNot a) (Claim.not φ))
    (hOnce : ∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Profiles.Holds a φ →
        Profiles.Holds (rOnce a) (once (prefixGrowth (ℕ ⊕ ℕ)) φ))
    (hge : ∀ t : Term forcedHost,
      t.ty.le (Term.foldTy FAtom.kind rAnd rOr rNot rOnce t)) :
    ∀ t : Term forcedHost,
      Term.foldTy FAtom.kind rAnd rOr rNot rOnce t = t.ty := by
  intro t
  have h1 := typing_least rAnd rOr rNot rOnce hAnd hOr hNot hOnce t
  have h2 := hge t
  generalize Term.foldTy FAtom.kind rAnd rOr rNot rOnce t = p at h1 h2 ⊢
  generalize t.ty = q at h1 h2 ⊢
  obtain ⟨d, g, m⟩ := p
  obtain ⟨d', g', m'⟩ := q
  cases d <;> cases g <;> cases m <;> cases d' <;> cases g' <;> cases m' <;>
    simp_all [Profile.le]

section Witnesses

open Effective.NonCertifiable Nat.Partrec

/-- A claim whose instance at one context on single-entry records is the
    complement of halting is not certifiable given the context. -/
private theorem not_given_of_halting {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)}
    (ξ₀ : Bool × Bool)
    (h : ∀ c : Code, φ [codeEntry c] ξ₀ ↔ ¬ (Code.eval c 0).Dom) :
    ¬ CertifiableGiven computable (inferInstance : Primcodable (Record (ℕ ⊕ ℕ)))
      (inferInstance : Primcodable (Bool × Bool)) φ := by
  intro hg
  have hc := Connectives.certifiable_comp (X := Unit) (X' := Unit)
    (f := fun w : Record (ℕ ⊕ ℕ) => (w, ξ₀))
    (Computable.pair Computable.id (Computable.const ξ₀)) id hg
  exact ComputablePred.halting_problem_not_re 0
    (REPred.of_eq
      (rePred_comp (certifiable_rePred hc ()) singletonRecord_computable)
      fun c => h c)

/-- The raw atom over a fixed window of one entry, with a log test: the
    first entry is stuck. -/
private def stuckFirst : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) :=
  .raw (.log fun l => ∃ e ∈ l, Diverges e) (.fixed 1)

private theorem stuckFirst_den (w : Record (ℕ ⊕ ℕ)) (ξ : Bool × Bool) :
    stuckFirst.den w ξ ↔ 1 ≤ w.length ∧ ∃ e ∈ w.take 1, Diverges e := by
  show foldClaim _ _ _ (.fixed 1) w ξ ↔ _
  rw [foldClaim_fixed_iff, indexedFold_list]
  rfl

private theorem stuckFirst_exact :
    Profiles.Exact (FAtom.kindOf ⟨false, true, true⟩) stuckFirst.den :=
  ⟨iff_of_true (foldClaim_determined _ _ _ (.fixed 1) rfl) rfl,
    iff_of_false (not_given_of_halting (false, false) fun c => by
      rw [stuckFirst_den]; simp [Diverges, entryCode_codeEntry])
      Bool.false_ne_true,
    iff_of_true
      (fun w w' ξ h hg => foldClaim_fixed_monotone _ _ _ 1 w w' ξ h hg) rfl⟩

/-- The raw atom over the whole record with a log test: the last entry is
    stuck. -/
private def stuckLast : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) :=
  .raw (.log fun l => ∃ e, l.getLast? = some e ∧ Diverges e) .whole

private theorem stuckLast_den (w : Record (ℕ ⊕ ℕ)) (ξ : Bool × Bool) :
    stuckLast.den w ξ ↔ ∃ e, w.getLast? = some e ∧ Diverges e :=
  foldClaim_list (.log fun l => ∃ e, l.getLast? = some e ∧ Diverges e) w ξ

private theorem stuckLast_exact :
    Profiles.Exact (FAtom.kindOf ⟨false, false, true⟩) stuckLast.den := by
  refine ⟨iff_of_true (foldClaim_determined _ _ _ .whole rfl) rfl,
    iff_of_false (not_given_of_halting (false, false) fun c => ?_)
      Bool.false_ne_true,
    iff_of_false (fun h => ?_) Bool.false_ne_true⟩
  · rw [stuckLast_den]; simp [Diverges, entryCode_codeEntry]
  · obtain ⟨e, he⟩ := Profiles.exists_diverges (Entry := ℕ ⊕ ℕ)
    obtain ⟨e', h1, h2⟩ := (stuckLast_den _ (false, false)).mp
      (h [e] [e, codeEntry Nat.Partrec.Code.zero] (false, false)
        ((stuckLast_den _ _).mpr ⟨e, rfl, he⟩)
        ⟨[codeEntry Nat.Partrec.Code.zero], rfl⟩)
    obtain rfl := Option.some.inj (by simpa using h1)
    exact not_diverges_settledEntry h2

/-- The raw atom over a fixed window of one entry with a world test: the
    first context bit, or the first entry stuck. -/
private def bitOrStuck : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) :=
  .raw (.world fun l ξ => ξ.1 = true ∨ ∃ e ∈ l, Diverges e) (.fixed 1)

private theorem bitOrStuck_den (w : Record (ℕ ⊕ ℕ)) (ξ : Bool × Bool) :
    bitOrStuck.den w ξ ↔
      1 ≤ w.length ∧ (ξ.1 = true ∨ ∃ e ∈ w.take 1, Diverges e) := by
  show foldClaim _ _ _ (.fixed 1) w ξ ↔ _
  rw [foldClaim_fixed_iff, indexedFold_list]
  rfl

private theorem bitOrStuck_exact :
    Profiles.Exact (FAtom.kindOf ⟨false, true, false⟩) bitOrStuck.den := by
  refine ⟨iff_of_false (fun h => ?_) Bool.false_ne_true,
    iff_of_false (not_given_of_halting (false, false) fun c => ?_)
      Bool.false_ne_true,
    iff_of_true
      (fun w w' ξ h hg => foldClaim_fixed_monotone _ _ _ 1 w w' ξ h hg) rfl⟩
  · have := (bitOrStuck_den _ _).mp
      ((h [codeEntry Nat.Partrec.Code.zero] (true, false) (false, false)).mp
        ((bitOrStuck_den _ _).mpr ⟨le_rfl, Or.inl rfl⟩))
    rcases this.2 with h' | ⟨e, he, hd⟩
    · exact Bool.noConfusion h'
    · obtain rfl := List.mem_singleton.mp (by simpa using he)
      exact not_diverges_settledEntry hd
  · rw [bitOrStuck_den]; simp [Diverges, entryCode_codeEntry]

/-- Written in the language over the whole record, with either test
    signature: the complete language presents any claim certifiable given
    the context, with a log test where the claim is determined. -/
private theorem program_whole (lg : Bool) :
    ∃ α : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)),
      α.form = ⟨true, false, lg⟩ ∧
        Profiles.Exact (FAtom.kindOf ⟨true, false, lg⟩) α.den := by
  obtain ⟨φ, hex⟩ :=
    Profiles.cube_realized_pair (Entry := ℕ ⊕ ℕ) ⟨lg, true, false⟩
  obtain ⟨c, t, hdet, hden⟩ := codeLang_complete φ (hex.2.1.mpr rfl)
  refine ⟨.program c t .whole, congrArg (Form.mk true false) ?_, hden ▸ hex⟩
  cases lg
  · cases hl : (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)).test c t |>.isLog
    · rfl
    · exact absurd
        (hex.1.mp (hden ▸ FAtom.det_sound (.program c t .whole) hl))
        Bool.false_ne_true
  · exact hdet (hex.1.mpr rfl)

/-- A constant test over the empty window: the claim that is always true. -/
private def alwaysTrue : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) :=
  .program () (.inl Code.zero) (.fixed 0)

private theorem alwaysTrue_den (w : Record (ℕ ⊕ ℕ)) (ξ : Bool × Bool) :
    alwaysTrue.den w ξ ↔ True := by
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨k, hk⟩ := (exists_evaln_iff Code.zero
    (Encodable.encode ([] : Record (ℕ ⊕ ℕ)))).mpr trivial
  refine ⟨k, Nat.zero_le _, ?_⟩
  show (Code.evaln k Code.zero (Encodable.encode
    (indexedFold (listMonoid (ℕ ⊕ ℕ)) (fun p => [p.1]) w 0 0))).isSome = true
  rw [indexedFold_list, List.take_zero]
  exact hk

private theorem alwaysTrue_exact :
    Profiles.Exact (FAtom.kindOf ⟨true, true, true⟩) alwaysTrue.den := by
  have h : alwaysTrue.den = fun _ _ => True := funext fun w => funext fun ξ =>
    propext (alwaysTrue_den w ξ)
  rw [h]
  refine ⟨iff_of_true (fun _ _ _ => Iff.rfl) rfl, iff_of_true ?_ rfl,
    iff_of_true (fun _ _ _ h _ => h) rfl⟩
  exact Profiles.given_of_computablePred (C := Bool × Bool) (ψ := fun _ => True)
    (ComputablePred.computable_iff.mpr
      ⟨fun _ => true, Computable.const true, by funext; simp⟩)

/-- A context test over the empty window: the claim "the first context bit
    is set". -/
private theorem program_bit :
    ∃ α : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)),
      α.form = ⟨true, true, false⟩ ∧
        Profiles.Exact (FAtom.kindOf ⟨true, true, false⟩) α.den := by
  have hp : ComputablePred
      fun q : Record (ℕ ⊕ ℕ) × (Bool × Bool) => q.2.1 = true :=
    (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq
      (Primrec.fst.comp Primrec.snd) (Primrec.const true)))
  obtain ⟨e, he⟩ := rePred_code (α := Record (ℕ ⊕ ℕ) × (Bool × Bool)) hp.to_re
  have hden : (FAtom.program
      (L := codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)) () (.inr e)
      (.fixed 0)).den = fun _ ξ => ξ.1 = true := by
    funext w ξ; apply propext
    show (∃ k, 0 ≤ w.length ∧ (Code.evaln k e (Encodable.encode
      (indexedFold (listMonoid (ℕ ⊕ ℕ)) (fun p => [p.1]) w 0 0,
        ξ))).isSome = true) ↔ _
    rw [indexedFold_list, List.take_zero]
    exact ⟨fun ⟨k, _, h⟩ => (he ([], ξ)).mpr ⟨k, h⟩,
      fun h => let ⟨k, hk⟩ := (he ([], ξ)).mp h; ⟨k, Nat.zero_le _, hk⟩⟩
  refine ⟨.program () (.inr e) (.fixed 0), rfl, ?_⟩
  rw [hden]
  refine ⟨iff_of_false (fun h => ?_) Bool.false_ne_true, iff_of_true ?_ rfl,
    iff_of_true (fun _ _ _ h _ => h) rfl⟩
  · exact Bool.false_ne_true ((h [] (false, false) (true, false)).mpr rfl)
  · exact Profiles.given_of_computablePred (C := Bool × Bool)
      (ψ := fun q => q.2.1 = true)
      (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq
        (Primrec.fst.comp Primrec.snd) (Primrec.const true)))

end Witnesses

/-- **Each atom form's type is best.** A type read off an atom's form alone
    (`g : Form → Profile`), sound on every atom of `codeLang` over `ℕ ⊕ ℕ`
    and `Bool × Bool`, is at most the form's calculated type
    (`FAtom.kindOf`), for every form.

    For each of the eight forms there is an atom of that form whose claim
    has exactly that form's calculated type, so `g` can set no bit the form
    does not. Written in the language over the whole record, the complete
    language supplies one (`codeLang_complete`); over a fixed window, a
    program over the empty window `[0, 0)` testing the context, or the
    record alone. Raw, the witnesses are the halting problem's
    (`Effective.NonCertifiable`): entry `0` stuck over `[0, 1)`; the last
    entry stuck over the whole record; the first context bit or entry `0`
    stuck, over `[0, 1)`; and a blind presentation (`blind`) of a claim
    owing everything (`Effective.Profiles.cube_realized_pair`). -/
theorem atom_form_best (g : Form → Profile)
    (hg : ∀ α : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)),
      Profiles.Holds (g α.form) α.den) :
    ∀ f, (g f).le (FAtom.kindOf f) := by
  intro f
  have key : ∃ α : FAtom (codeLang (Entry := ℕ ⊕ ℕ) (X := Bool × Bool)),
      α.form = f ∧ Profiles.Exact (FAtom.kindOf f) α.den := by
    obtain ⟨p, fx, lg⟩ := f
    cases p
    · cases fx
      · cases lg
        · obtain ⟨φ, hφ⟩ :=
            Profiles.cube_realized_pair (Entry := ℕ ⊕ ℕ) ⟨false, false, false⟩
          exact ⟨blind φ, rfl, (blind_den φ).symm ▸ hφ⟩
        · exact ⟨stuckLast, rfl, stuckLast_exact⟩
      · cases lg
        · exact ⟨bitOrStuck, rfl, bitOrStuck_exact⟩
        · exact ⟨stuckFirst, rfl, stuckFirst_exact⟩
    · cases fx
      · exact program_whole lg
      · cases lg
        · exact program_bit
        · exact ⟨alwaysTrue, rfl, alwaysTrue_exact⟩
  obtain ⟨α, hf, hex⟩ := key
  exact hf ▸ (hg α).le_of_exact (hf ▸ hex)

end Effective.Language
