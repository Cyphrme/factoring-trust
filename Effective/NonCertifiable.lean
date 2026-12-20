import Effective.Computable
import Mathlib.Computability.PartrecCode

/-!
# Effective.NonCertifiable — determined claims no computable checker decides

**Rank: structures (3), the computable stratum.** It reads the foundation's
conditions (`Core.Foundation.Model`: `Determined`, `Certifiable`,
`Monotone`) and the certifiability trilemma of `Effective.Computable`, and
contributes the halting build: the realizations of the profiles that are
determined and not certifiable, the witnesses on which the cube's
certifiability bit is independent (`Effective.Profiles`) and which carry the
Gödel-shaped limit of the stratum (`no_sound_complete_prover`).

The profiles that are determined and not certifiable, monotone or not, need
witnesses, and their cited witness, generator degeneracy, is not a `Claim` the
development models, so it cannot supply them. This module
exhibits them: two genuine `Claim`s,
`Determined`, one `Monotone` and one not, each **proved** — not posited — to admit
no computable-stratum evidence scheme.

## Where the non-certifiability comes from

Not from a hypothesis. Certifiability at the computable stratum is Σ₁:
`certifiable_rePred` below identifies it with Mathlib's `REPred` (recursive
enumerability), and the two claims' projections
restrict, along a computable embedding, to the *complement* of the halting
predicate, which `ComputablePred.halting_problem_not_re` refutes. The consequence
is then read off the certifiability trilemma (`certifiability_trilemma_impossibility`):
no `Computable` commitment function admits even a *snapshot* verifier with a
`ComputablePred` check for either claim.

This is a different witness from generator degeneracy, which is Rice–Shapiro-grade
and stays cited; divergence of a committed build is Π₁ and is
mechanized here. Both witness the same profile, and the profile needs one witness.

## The alphabet hypothesis, and why some hypothesis is unavoidable

`Entry` is a bare type parameter, so a claim over `Record Entry = List Entry` can
only reach a non-Σ₁ predicate if the alphabet is rich enough to name programs.
`[Denumerable Entry]` — the alphabet is countably infinite under a computable
coding — is the hypothesis taken here, and it is a hypothesis about the *alphabet*, never about
certifiability.

Some such hypothesis is forced, and `certifiable_of_isEmpty` proves it: over
an empty alphabet `Record` collapses to `{[]}` and *every* claim that reads only
the record is computably certifiable, so no claim there lacks certifiability: the degenerate
case stated as a theorem rather than left as a warning.

`[Denumerable Entry]` is satisfiable (nothing in `Core` constrains `Entry`'s
cardinality; `Entry := ℕ` is a model), so the results below are not vacuous. It is
the same conditional grade every result in `Effective` already carries, which
assumes `[Primcodable Entry]` throughout.
-/

namespace Effective.NonCertifiable

open Factoring Effective

variable {Entry Context : Type}

/-! ## Σ₁ membership *is* recursive enumerability -/

/-- Certifiability at the computable stratum — a Σ₁-witness checker that is
    `ComputablePred`, existentially quantified over the witness type — makes the
    claim, read at any one context, Mathlib's `REPred`, the domain of a partial
    computable function. The bridge is an unbounded search over the witness
    type's `Primcodable` coding: `Nat.rfind` scans ℕ, decodes each index as a candidate
    witness, and halts on the first one the checker accepts. Without this, no
    computable-stratum claim can be *refuted*, only established. -/
theorem certifiable_rePred {R X : Type} [Primcodable R] {φ : R → X → Prop}
    (h : Factoring.Certifiable computable (inferInstance : Primcodable R) φ)
    (ξ : X) : REPred fun w => φ w ξ := by
  obtain ⟨W, hWPC, Chk, hChk, hiff⟩ := h
  letI := hWPC
  -- The checker as a `Bool`-valued computable function. `computable_iff` supplies it
  -- directly, so the `Decidable` instance bundled inside `ComputablePred` never has to
  -- be threaded through the search below (where it would be needed at a *different*
  -- argument shape than the one the bundle carries).
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.1 hChk
  have hgiff : ∀ (w : R) (t : W), Chk w t ↔ g (w, t) = true := fun w t =>
    (congrFun hgeq (w, t)).to_iff
  -- The search predicate: index `n` succeeds iff it codes a witness the checker accepts.
  have hqc : Computable₂ fun (w : R) (n : ℕ) =>
      ((Encodable.decode (α := W) n).map fun t => g (w, t)).getD false :=
    Computable.option_getD
      (Computable.option_map (Computable.decode.comp Computable.snd)
        (hg.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)))
      (Computable.const false)
  refine (Partrec.dom_re (Partrec.rfind (Computable₂.partrec₂ hqc))).of_eq fun w => ?_
  constructor
  · intro hdom
    obtain ⟨n, hn, -⟩ := Nat.rfind_dom.1 hdom
    simp only [PFun.coe_val, Part.mem_some_iff] at hn
    refine (hiff w ξ).2 ?_
    rcases hdec : Encodable.decode (α := W) n with - | t
    · rw [hdec] at hn; simp at hn
    · rw [hdec] at hn
      exact ⟨t, (hgiff w t).2 (by simpa using hn.symm)⟩
  · intro hψ
    obtain ⟨t, ht⟩ := (hiff w ξ).1 hψ
    -- `encode t` is an index the search accepts, and every earlier index is total.
    refine Nat.rfind_dom.2 ⟨Encodable.encode t, ?_, fun {_} _ => trivial⟩
    simp [PFun.coe_val, Encodable.encodek, (hgiff w t).1 ht]

/-- **Converse of `certifiable_rePred` (Kleene normal form):** a determined
    claim whose projection at a fixed context `ξ₀` is `REPred` is certifiable
    at the computable stratum. The certificate is a step bound `k : ℕ`, and the
    checker runs the bounded evaluator `Nat.Partrec.Code.evaln` on the record's
    encoding. -/
theorem rePred_certifiable {R X : Type} [Primcodable R] {φ : R → X → Prop}
    (hd : Determined φ) (ξ₀ : X) (hre : REPred fun w => φ w ξ₀) :
    Factoring.Certifiable computable (inferInstance : Primcodable R) φ := by
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 hre
  have hdec : ComputablePred
      (fun p : R × ℕ => (Nat.Partrec.Code.evaln p.2 e (Encodable.encode p.1)).isSome = true) :=
    PrimrecPred.computablePred
      (Primrec.eq.comp
        (Primrec.option_isSome.comp
          (Nat.Partrec.Code.primrec_evaln.comp
            (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const e))
              (Primrec.encode.comp Primrec.fst))))
        (Primrec.const true))
  refine ⟨ℕ, inferInstance,
    fun w k => (Nat.Partrec.Code.evaln k e (Encodable.encode w)).isSome = true,
    hdec, fun w ξ => ?_⟩
  rw [hd w ξ ξ₀]
  have hdom : (Nat.Partrec.Code.eval e (Encodable.encode w)).Dom ↔ φ w ξ₀ := by
    rw [he]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  rw [← hdom]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
    exact Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound hx⟩

/-- **Certifiability at the computable stratum is recursive enumerability**:
    for a determined claim, certifiability at `computable` holds iff its
    projection at a fixed context `ξ₀` is `REPred`. -/
theorem certifiable_iff_rePred {R X : Type} [Primcodable R] {φ : R → X → Prop}
    (hd : Determined φ) (ξ₀ : X) :
    Factoring.Certifiable computable (inferInstance : Primcodable R) φ ↔
      REPred fun w => φ w ξ₀ :=
  ⟨fun h => certifiable_rePred h ξ₀, rePred_certifiable hd ξ₀⟩

/-- **Certifiability given the context at the computable stratum is recursive
    enumerability on record–context pairs.** -/
theorem certifiableGiven_iff_rePred {R X : Type} [Primcodable R] [Primcodable X]
    {φ : R → X → Prop} :
    Factoring.CertifiableGiven computable (inferInstance : Primcodable R)
      (inferInstance : Primcodable X) φ ↔
      REPred fun p : R × X => φ p.1 p.2 :=
  certifiable_iff_rePred (fun _ _ _ => Iff.rfl) ()

/-- `REPred` is closed under precomposition with a `Computable` map — the restriction
    step both refutations take. Stated here because `REPred` unfolds to `Partrec`, so
    dot notation on an `REPred` hypothesis goes looking for a nonexistent
    `REPred.comp`. -/
theorem rePred_comp {α β} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : REPred p) (hf : Computable f) : REPred fun a => p (f a) :=
  Partrec.comp hp hf

/-! ## The degenerate alphabet — why the hypothesis below is forced -/

/-- Over an empty alphabet `Record` has exactly one element, so every claim that
    reads only the record is computably certifiable and no claim lacks certifiability:
    it is the alphabet's richness, not any choice of claim, that makes
    non-certifiability reachable at all. -/
theorem certifiable_of_isEmpty [Primcodable Entry] [IsEmpty Entry] {X : Type}
    (ψ : Record Entry → Prop) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w (_ : X) => ψ w) := by
  classical
  have hnil : ∀ w : Record Entry, w = [] := fun w => match w with
    | [] => rfl
    | e :: _ => (IsEmpty.false e).elim
  refine ⟨Unit, inferInstance, fun w _ => ψ w, ?_,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  refine ComputablePred.computable_iff.2
    ⟨fun _ => decide (ψ ([] : Record Entry)), Computable.const _, funext fun p => propext ?_⟩
  rw [hnil p.1]
  exact (decide_eq_true_iff).symm

/-! ## Provability is certifiable

A proof system is a computable relation `Prf p e`, read: `p` proves that the
program `e` names diverges. Reading provability over the record, as "some entry of
the record is proved to diverge", gives a claim whose certificate is the entry
and its proof, so it is certifiable at the computable stratum. Only the coding of
entries is used, so the alphabet is `Primcodable`, not `Denumerable`. -/

section Provability

variable [Primcodable Entry]

/-- Provability by a computable proof system, read over the record, is certifiable
    at the computable stratum. The certificate is a position in the record and a
    proof of the divergence of the entry found there; the checker reads that entry
    off the record and runs the computable check of the proof system. -/
theorem provable_certifiable (Prf : ℕ → Entry → Prop)
    (hPrf : ComputablePred fun q : ℕ × Entry => Prf q.1 q.2) (Context : Type) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w (_ : Context) => ∃ e ∈ w, ∃ p, Prf p e) := by
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.1 hPrf
  have hgiff : ∀ (p : ℕ) (e : Entry), Prf p e ↔ g (p, e) = true := fun p e =>
    (congrFun hgeq (p, e)).to_iff
  -- The checker, as a `Bool`-valued computable function of the record and the
  -- position-and-proof certificate.
  have hf : Computable fun x : Record Entry × (ℕ × ℕ) =>
      ((x.1[x.2.1]?).map fun e => g (x.2.2, e)).getD false :=
    Computable.option_getD
      (Computable.option_map
        (Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (hg.comp (Computable.pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))
      (Computable.const false)
  refine ⟨ℕ × ℕ, inferInstance,
    fun w t => ∃ e, w[t.1]? = some e ∧ Prf t.2 e, ?_, fun w _ => ?_⟩
  · refine ComputablePred.computable_iff.2 ⟨_, hf, funext fun x => propext ?_⟩
    obtain ⟨w, i, p⟩ := x
    simp only
    rcases hw : w[i]? with - | e
    · simp
    · simp [hgiff]
  · constructor
    · rintro ⟨e, he, p, hp⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
      exact ⟨(i, p), e, hi, hp⟩
    · rintro ⟨⟨i, p⟩, e, hi, hp⟩
      exact ⟨e, List.mem_of_getElem? hi, p, hp⟩

end Provability

/-! ## Reading an entry as a program

`Denumerable Entry` gives a computable bijection `Entry ≃ Code` in both directions,
which is all the two witnesses need: it lets a claim about the record speak about the
programs its entries name, and it lets the halting predicate be restricted back onto
single-entry records. -/

section Alphabet

variable [Denumerable Entry]

/-- The program an entry names, under the alphabet's own coding. -/
def entryCode (e : Entry) : Nat.Partrec.Code :=
  Denumerable.ofNat Nat.Partrec.Code (Encodable.encode e)

/-- The entry naming a given program — `entryCode`'s inverse, and the direction the
    refutations need computable. -/
def codeEntry (c : Nat.Partrec.Code) : Entry :=
  Denumerable.ofNat Entry (Encodable.encode c)

theorem entryCode_codeEntry (c : Nat.Partrec.Code) :
    entryCode (codeEntry (Entry := Entry) c) = c := by
  simp [entryCode, codeEntry, Denumerable.encode_ofNat, Denumerable.ofNat_encode]

theorem codeEntry_computable : Computable (codeEntry : Nat.Partrec.Code → Entry) :=
  (Computable.ofNat Entry).comp Computable.encode

/-- A single-entry record, as a computable function of the program it names. This is
    the embedding along which both claims restrict to the halting predicate. -/
theorem singletonRecord_computable :
    Computable fun c : Nat.Partrec.Code => ([codeEntry (Entry := Entry) c] : Record Entry) :=
  Computable₂.comp Computable.list_cons codeEntry_computable (Computable.const [])

/-- The entry's build never terminates: the program it names diverges on input `0`.
    A Π₁ property of the bytes — determined by the record, and the complement of a
    Σ₁-complete one. -/
def Diverges (e : Entry) : Prop := ¬ (Nat.Partrec.Code.eval (entryCode e) 0).Dom

/-- A settled build, exhibited: `Code.zero` halts on every input, so the entry naming
    it is a concrete non-`Diverges` entry. This is what makes the non-monotone
    witness's flip a construction rather than an existence claim. -/
theorem not_diverges_settledEntry :
    ¬ Diverges (codeEntry (Entry := Entry) Nat.Partrec.Code.zero) := by
  intro h
  refine h ?_
  rw [entryCode_codeEntry]
  exact trivial

end Alphabet

/-! ## Determined, monotone, not certifiable: "trust the voucher"

"Some build in the record never terminates." Fixed by the bytes, monotone (an entry
already in the record stays in it), and not semi-decidable: restricted to
single-entry records it *is* the complement of the halting predicate. -/

section Witnesses

variable [Denumerable Entry]

/-- The `(D, ¬C, M)` witness: the record contains an entry whose build diverges. -/
def stuckClaim (Context : Type) : Claim Entry Context := fun w _ => ∃ e ∈ w, Diverges e

theorem stuckClaim_determined (Context : Type) :
    Factoring.Determined (stuckClaim (Entry := Entry) Context) :=
  fun _ _ _ => Iff.rfl

/-- Appending can only add entries, so a divergent entry present in `w` is still
    present in any `w'` extending it. -/
theorem stuckClaim_monotone (Context : Type) :
    Factoring.Monotone (prefixGrowth Entry) (stuckClaim (Entry := Entry) Context) := by
  rintro w w' _ ⟨e, hmem, hdiv⟩ ⟨u, rfl⟩
  exact ⟨e, List.mem_append_left u hmem, hdiv⟩

/-- **The non-certifiability, proved.** Restricting the claim, at any context,
    along `c ↦ [codeEntry c]` gives exactly `¬(eval c 0).Dom`, which is not r.e.
    (`ComputablePred.halting_problem_not_re`); `certifiable_rePred` carries that
    back to certifiability. -/
theorem stuckClaim_not_certifiable (Context : Type) [Nonempty Context] :
    ¬ Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (stuckClaim (Entry := Entry) Context) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq
    (rePred_comp (certifiable_rePred h Classical.ofNonempty) singletonRecord_computable)
    fun c => ?_
  simp [stuckClaim, Diverges, entryCode_codeEntry]

/-! ## No prover is complete

If every true divergence claim were provable by a computable proof system, the
claim "some entry of the record is provably divergent" would be `stuckClaim`.
That claim is certifiable by `provable_certifiable`, and `stuckClaim` is not. -/

/-- **The semantic form of Gödel's first incompleteness theorem, at the voucher's
    face.** No sound computable proof system proves every true divergence claim:
    some entry names a program that never halts, and no proof of it exists. The
    argument is the halting argument of Turing and Kleene. A system that proved
    every true divergence claim would make `stuckClaim` provability, which
    `provable_certifiable` makes certifiable, and `stuckClaim_not_certifiable`
    refutes that. This is the statement about proof systems whose sentences are the
    divergence claims themselves; that a sound, effectively axiomatized theory
    induces such a proof system is not proved here. -/
theorem no_sound_complete_prover (Prf : ℕ → Entry → Prop)
    (hPrf : ComputablePred fun q : ℕ × Entry => Prf q.1 q.2)
    (hsound : ∀ p e, Prf p e → Diverges e) :
    ¬ ∀ e, Diverges e → ∃ p, Prf p e := by
  intro hcomplete
  refine stuckClaim_not_certifiable (Entry := Entry) Unit ?_
  have : stuckClaim (Entry := Entry) Unit = fun w _ => ∃ e ∈ w, ∃ p, Prf p e :=
    funext fun w => funext fun _ => propext
      ⟨fun ⟨e, he, hd⟩ => ⟨e, he, hcomplete e hd⟩,
       fun ⟨e, he, p, hp⟩ => ⟨e, he, hsound p e hp⟩⟩
  rw [this]
  exact provable_certifiable Prf hPrf Unit

/-! ## Determined, neither certifiable nor monotone

"No build in the record has terminated." Fixed by the bytes and non-certifiable for
the same reason, but refuted by the next append that lands a settled build — the
monotonicity failure is exhibited, not assumed. -/

/-- Every entry in the record names a divergent build. -/
def unsettledClaim (Context : Type) : Claim Entry Context := fun w _ => ∀ e ∈ w, Diverges e

theorem unsettledClaim_determined (Context : Type) :
    Factoring.Determined (unsettledClaim (Entry := Entry) Context) :=
  fun _ _ _ => Iff.rfl

/-- Non-monotone via the `[] → [codeEntry Code.zero]` flip: the empty record satisfies
    the claim vacuously, and appending the entry naming a halting program refutes it. -/
theorem unsettledClaim_not_monotone [Nonempty Context] :
    ¬ Factoring.Monotone (prefixGrowth Entry) (unsettledClaim (Entry := Entry) Context) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  have h0 : unsettledClaim Context ([] : Record Entry) ξ := by simp [unsettledClaim]
  have hext : ([] : Record Entry) ⊑ [codeEntry (Entry := Entry) Nat.Partrec.Code.zero] :=
    ⟨[codeEntry (Entry := Entry) Nat.Partrec.Code.zero], by simp⟩
  exact not_diverges_settledEntry
    (hmono [] _ ξ h0 hext _ (List.mem_singleton_self _))

/-- `unsettledClaim`'s non-certifiability, by the same restriction as
    `stuckClaim_not_certifiable`. -/
theorem unsettledClaim_not_certifiable (Context : Type) [Nonempty Context] :
    ¬ Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (unsettledClaim (Entry := Entry) Context) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq
    (rePred_comp (certifiable_rePred h Classical.ofNonempty) singletonRecord_computable)
    fun c => ?_
  simp [unsettledClaim, Diverges, entryCode_codeEntry]

/-! ## No verifier, by the certifiability trilemma

The certifiability trilemma's pick-two impossibility
(`certifiability_trilemma_impossibility`, the contrapositive of
`Factoring.Verifiable.certifiable`) turns each non-certifiability into the
statement about verification: no verifier with a computable check,
over any `Computable` commitment function, along equality or along the growth.
`stuckClaim_no_snapshot_scheme` is its instance at the snapshot, the witness
that the impossibility is not vacuous. -/

/-- `stuckClaim` has no snapshot verifier with a
    `ComputablePred` check, over any computable commitment function. -/
theorem stuckClaim_no_snapshot_scheme (Context : Type) [Nonempty Context] {Comm : Type}
    [Primcodable Comm] (C : Record Entry → Comm) (hC : Computable C) :
    ¬ Factoring.Verifiable computable (inferInstance : Primcodable Comm) C Eq
      (stuckClaim Context) :=
  certifiability_trilemma_impossibility C hC (fun _ => rfl) _ (stuckClaim_not_certifiable Context)

/-- The enduring form, which is the one `stuckClaim`'s monotonicity would
    otherwise buy: the trilemma covers verification along the growth as much as
    along equality. -/
theorem stuckClaim_no_enduring_scheme (Context : Type) [Nonempty Context] {Comm : Type}
    [Primcodable Comm] (C : Record Entry → Comm) (hC : Computable C) :
    ¬ Factoring.Verifiable computable (inferInstance : Primcodable Comm) C
      (prefixGrowth Entry).grow (stuckClaim Context) :=
  certifiability_trilemma_impossibility C hC ext_refl _ (stuckClaim_not_certifiable Context)

end Witnesses

end Effective.NonCertifiable

open Factoring

/-! ## Instances at `Entry := ℕ`

Mathlib's `Denumerable ℕ` meets the alphabet hypothesis this module needs,
so its claims are inhabited at the simplest alphabet. -/

/-- The determined, monotone claim no computable checker certifies. -/
example : ¬ Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
    (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool) :=
  Effective.NonCertifiable.stuckClaim_not_certifiable Bool
