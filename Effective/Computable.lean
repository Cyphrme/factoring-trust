import Core
import Log.ListModel
import Log.Equivocation
import Mathlib.Computability.Halting

/-!
# Effective.Computable — the characterization at the computable stratum

**Rank: structures (3), the computable stratum.** It reads the foundation's
model and characterization (`Core.Foundation.Model`,
`Core.Foundation.Characterization`) and the representation's lines
(`Core.Foundation.Representation`), and contributes the stratum itself and
the instances of the foundation's theorems at it: `computable` is a
`Factoring.Stratum`, `computable_closed` its closure, and
`characterization` the characterization over a commitment there.

`Core`'s results read at Turing computability: every hypothesis that a map
or a verifier predicate is admissible is a posited `Computable` or
`ComputablePred` hypothesis. `Core` stays Mathlib-free; this library is the
one that takes the dependency.

## `Decidable` and `ComputablePred` are logically independent

`Classical.propDecidable` gives *every* predicate a `Decidable` instance, including
the halting predicate, yet Mathlib proves that exact predicate is not `ComputablePred`
(`ComputablePred.halting_problem`). No closure lemma repairs this, so every
`Computable`/`ComputablePred` hypothesis below is posited as a bare argument — never
derived from a `Decidable` instance, `Classical.propDecidable`, or any
classical/noncomputable source.

## The computable stratum is an instance of `Factoring.Stratum`

`computable` below is the stratum with `Primcodable` encodings,
`ComputablePred` verifiers, and `Computable` maps, and `computable_closed`
is its closure. The biconditionals are then `Core`'s theorems at this
instance: `characterization` is `Factoring.characterization`
(`Core.Given.Deployed`) at this stratum, over any record type and any
reflexive growth, inclusion as much as prefix, and the snapshot form is
`Factoring.snapshot` at this stratum. `Factoring.Verifiable.certifiable`
gives the certifiability trilemma's pick-two impossibility
(`certifiability_trilemma_impossibility`).

## The factoring is canonical

The factoring is canonical at this stratum as at any: of a claim's four
verification questions, snapshot or enduring, at the oracle or at a closed
stratum, the representation theorem's hidden lines (`non_crossing`) answer
each by the three conditions,
and `Factoring.unique_fibred` shows that any factoring into a condition on
the claim, one on the power asked only of claims meeting it, and one on
growth, each vacuous where its part is trivial, has those same factors;
`computable_closed` makes this stratum one of them.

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

The anchor construction's verifier checks `Γ.VC`; the snapshot leg is the
same construction at the discrete growth (`Factoring.eqCommitment`), whose
extension check is **raw equality** of committed values, since a snapshot
verifier commits to *this* record, not one reached from an earlier one via
monotonicity. At a general stratum that equality needs its own hypothesis,
the premise of admissibility that equality of committed values is decided
(`Core.Given.Signature`). At the computable stratum it is discharged:
equality on any `[Primcodable Comm]` type is `PrimrecRel` by Mathlib's
encode-then-compare construction (`Primrec.eq`), with no case analysis on
`Comm`, so the snapshot form here needs no `Comm`-equality hypothesis.
-/

namespace Effective

open Factoring Log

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

/-- **Decided equality is free at the computable stratum.** Equality on any
    `Primcodable` type is `ComputablePred`, by Mathlib's encode-then-compare
    construction (`Primrec.eq`): `Setting.Runs`' decided-equality clauses
    cost nothing here. -/
theorem computable_dec_eq {α : Type} [Primcodable α] :
    ComputablePred (fun p : α × α => p.1 = p.2) := by
  haveI : DecidableEq α := Encodable.decidableEqOfEncodable α
  obtain ⟨d, hp⟩ := (Primrec.eq (α := α)).comp Primrec.fst Primrec.snd
  exact ⟨d, hp.to_comp⟩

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

/-- The certifiability trilemma's pick-two impossibility: sound, complete,
    computable — pick two. A claim no computable checker decides has no
    verifier with a `ComputablePred` check, over any `Computable` commitment
    function and along any reflexive relation — equality for a snapshot, the
    growth for endurance; a verifier's completeness is part of its definition,
    so the statement is the missing soundness-with-computability. It is the
    reading behind the static-analysis trilemma (Rice): a verifier within the
    checker's power that is sound and complete would decide a property no
    computable checker certifies. The contrapositive of
    `Factoring.Verifiable.certifiable`. -/
theorem certifiability_trilemma_impossibility {R X Comm : Type} [Primcodable R]
    [Primcodable Comm] (C : R → Comm) (hC : Computable C) {reach : R → R → Prop}
    (hrefl : ∀ w, reach w w) (φ : R → X → Prop)
    (hnc : ¬ Factoring.Certifiable computable (inferInstance : Primcodable R) φ) :
    ¬ Factoring.Verifiable computable (inferInstance : Primcodable Comm) C reach φ :=
  fun hv => hnc (hv.certifiable computable_closed hC hrefl)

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

/-- `Log.idCommitment`'s `VC`, restated at the computable stratum:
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

/-! ## Equivocation at the computable stratum -/

private theorem agreeClaim_computablePred {E : Type} [Primcodable E]
    (p₁ p₂ : Record Entry → Record E) (hp₁ : Computable p₁) (hp₂ : Computable p₂) :
    ComputablePred (fun w : Record Entry => Consistent (prefixGrowth E) (p₁ w) (p₂ w)) := by
  have hf1 : Computable (fun w : Record Entry => (p₁ w, p₂ w, ())) :=
    hp₁.pair (hp₂.pair (Computable.const ()))
  have hf2 : Computable (fun w : Record Entry => (p₂ w, p₁ w, ())) :=
    hp₂.pair (hp₁.pair (Computable.const ()))
  have h1 := ComputablePred.comp (extComputable (Entry := E)) hf1
  have h2 := ComputablePred.comp (extComputable (Entry := E)) hf2
  obtain ⟨d1, c1⟩ := h1
  obtain ⟨d2, c2⟩ := h2
  refine ⟨fun w => @instDecidableOr _ _ (d1 w) (d2 w), ?_⟩
  exact (Computable₂.comp Primrec.or.to_comp c1 c2).of_eq fun w =>
    (@Bool.decide_or _ _ (@instDecidableOr _ _ (d1 w) (d2 w)) (d1 w) (d2 w)).symm

/-- Agreement of two computable log views is computably certifiable. -/
theorem agreeClaim_certifiable {E : Type} [Primcodable E] (Context : Type)
    (p₁ p₂ : Record Entry → Record E) (hp₁ : Computable p₁) (hp₂ : Computable p₂) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (agreeClaim (X := Context) (prefixGrowth E) p₁ p₂) :=
  ⟨Unit, inferInstance, fun w _ => Consistent (prefixGrowth E) (p₁ w) (p₂ w),
    ComputablePred.comp (agreeClaim_computablePred p₁ p₂ hp₁ hp₂) Computable.fst,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- Disagreement of two computable log views is computably certifiable. -/
theorem divergeClaim_certifiable {E : Type} [Primcodable E] (Context : Type)
    (p₁ p₂ : Record Entry → Record E) (hp₁ : Computable p₁) (hp₂ : Computable p₂) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (divergeClaim (X := Context) (prefixGrowth E) p₁ p₂) :=
  ⟨Unit, inferInstance, fun w _ => ¬ Consistent (prefixGrowth E) (p₁ w) (p₂ w),
    ComputablePred.not
      (ComputablePred.comp (agreeClaim_computablePred p₁ p₂ hp₁ hp₂) Computable.fst),
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **Agreement of two computable views has a computable snapshot verifier**
    over any commitment to the log whose commitment function is computable:
    the commitment binds (`prefix_commitment_binds`), so `Factoring.snapshot`
    applies directly via `agreeClaim_certifiable` and `computable_dec_eq`. -/
theorem agreeClaim_snapshot_computable {E Comm : Type} [Primcodable E] [Primcodable Comm]
    (Context : Type) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (hC : Computable Γ.C)
    (p₁ p₂ : Record Entry → Record E) (hp₁ : Computable p₁) (hp₂ : Computable p₂) :
    Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C Eq
      (agreeClaim (X := Context) (prefixGrowth E) p₁ p₂) :=
  (Factoring.snapshot computable_closed Γ.C
    (cohesive_of_binding _ (prefix_commitment_binds Γ)) hC computable_dec_eq _).mpr
    (agreeClaim_certifiable Context p₁ p₂ hp₁ hp₂)

/-- **Disagreement of two computable growing views has a computable enduring
    verifier** over any commitment to the log whose commitment function and
    extension check are computable: via `Effective.characterization`,
    `divergeClaim_certifiable`, and `divergence_monotone`. -/
theorem divergeClaim_enduring_computable {E Comm : Type} [Primcodable E] [Primcodable Comm]
    (Context : Type) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    [Primcodable Γ.VCProof] (hC : Computable Γ.C)
    (hVC : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2))
    (p₁ p₂ : Record Entry → Record E) (hp₁ : Computable p₁) (hp₂ : Computable p₂)
    (hm₁ : ∀ w w', w ⊑ w' → p₁ w ⊑ p₁ w')
    (hm₂ : ∀ w w', w ⊑ w' → p₂ w ⊑ p₂ w') :
    Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C
      (prefixGrowth Entry).grow (divergeClaim (X := Context) (prefixGrowth E) p₁ p₂) :=
  (characterization Γ hC hVC _).mpr
    ⟨divergeClaim_certifiable Context p₁ p₂ hp₁ hp₂,
      divergence_monotone (fun _ _ _ => ext_trans)
        (fun _ _ _ ha hb => prefix_consistent_below ha hb) p₁ p₂ hm₁ hm₂⟩

end Effective
