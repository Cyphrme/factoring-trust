import Core.Given.Cohesion
import Core.Given.Deployed
import Core.Foundation.Representation

/-!
# Core.Given.Erasure — erasure: append-only is not a component

**Rank: the given (1).** It reads the foundation at the oracle, with the
context hidden: the hidden line of the representation theorem along the
growth (`non_crossing_hidden_oracle_G`), which makes a claim enduring
exactly when it is determined and monotone, and the closure of growth
(`Growth.star`, `mono_closure`). It contributes the growth, a component of the
instance that the reach parameter ranges over, by the claims it lets endure:
what monotonicity sees of a growth is its closure as an order
(`enduring_le_iff_star_le`), and
Erasure, that presence endures exactly when growth erases nothing, is that
order invariant's instance at inclusion growth, a corollary registered in
`Checks.Laws` (`presence_endures_iff_erases_nothing`). The necessity half
(`erases_nothing_of_presence_verifiable`) holds at every stratum and over
any commitment function.

A record of entries (`Record`) may grow in any way the setting allows. Whether
it erases is not part of the model; it is forced only relative to a goal
(`Core.Given.Signature`, the last row). **Erasure**: over any reflexive
growth, every claim that an entry is present endures exactly when growth
erases nothing (`presence_endures_iff_erases_nothing`), that is, when it is
contained in inclusion (`ErasesNothing`). Erasing nothing is the weakest
condition on growth under which presence endures. Appending erases nothing,
so a log is a monimograph (`prefix_erases_nothing`, at the log, below);
overwriting erases (`overwrite_erases`), so a map
alone is not, and a map backed by a log is, because its record is the log.
Where growth erases, some presence claim is not monotone and owes a watcher
(`overwrite_presence_not_verifiable`).

Any claim positive in presence, one that stays true when entries are added,
is monotone over growth that erases nothing (`positive_presence_monotone`):
the presence claims, an entry's refutation recorded beside it, and a lifted
claim are all instances.

Inclusion is the evidence record's growth: reflexive, transitive, and not
antisymmetric (`incl_not_antisymm`), so binding is not forced there, and a
commitment that keeps only which entries occur does not bind
(`factSet_not_injective`).

Finally, any reflexive coupled growth on the full product `R × X` collapses
onto its projected growth on `R` (`coupledSound_iff_push`,
`coupledVerifiable_iff_push`), showing that unrestricted coupled transitions
add no fourth factor; stepping outside the product model requires restricting
soundness to a proper invariant subset `Ω ⊂ R × X`.
-/

namespace Factoring

universe u

variable {Entry Context : Type}

/-! ## Element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and prefix's
antisymmetry (`ext_antisymm`, `Core.Foundation.AtTheLog`) has no analogue, and
binding is not forced over it (`factSet_not_injective`). `characterization` holds over
it regardless. -/

/-- Element inclusion: every entry of `w` occurs in `w'`. -/
def Incl (w w' : Record Entry) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record Entry) : Incl w w := fun _ he => he

/-- The inclusion growth: fact bases grow by inclusion. -/
def inclGrowth (Entry : Type) : Growth (Record Entry) := ⟨Incl, incl_refl⟩

/-- **The step CALM's monotonicity direction shares with the monotonicity
    leg.** Ameloot, Neven and Van den Bussche's proof (Theorem 5.8) that a
    query computed by a coordination-free program is monotone is
    `Verifiable.monotone` over inclusion, applied to two facts of their
    network model, which are cited here and not mechanized. `cf` carries
    coordination-freedom, which their definition states together with
    network-independence (the output does not depend on how the input is
    distributed over the nodes), and the program computing the query: an
    output fact holding of `I` is emitted at some node from a fragment
    `K ⊆ I` of its input, with no message received. `L1` carries
    consistency and network-independence: such an emission recurs on every
    larger input, so the claim holds there. The scheme is "some fragment of
    `I` emits `n`", verified at the oracle, and the leg does the rest. -/
theorem monotone_of_local_emission {Entry Loc : Type}
    (φ : Record Entry → Prop) (out : Record Entry → Loc → Prop)
    (cf : ∀ I, φ I → ∃ K n, Incl K I ∧ out K n)
    (L1 : ∀ K n, out K n → ∀ J, Incl K J → φ J) :
    Monotone (inclGrowth Entry) (fun I (_ : Unit) => φ I) :=
  Verifiable.monotone (S := oracle.{0}) (eC := PUnit.unit) (C := id)
    ⟨⟨Record Entry × Loc, PUnit.unit, fun I c => Incl c.1 I ∧ out c.1 c.2,
      trivial, fun I _ h =>
        let ⟨K, n, hK, ho⟩ := cf I h; ⟨(K, n), hK, ho⟩⟩,
     fun _ c ⟨hK, ho⟩ _ _ hw =>
      L1 c.1 c.2 ho _ (fun e he => hw e (hK e he))⟩

/-! ## What monotonicity sees of growth: its closure

Monotonicity along a growth is monotonicity along its reflexive-transitive
closure (`mono_closure`), so the determined claims monotone along `G` are
read off `G.star` alone. The order form: over a context with a value, every
determined claim monotone along `G'` is monotone along `G` exactly when
`G`'s closure lies in `G'`'s (`enduring_le_iff_star_le`). Back is
`mono_closure`; forward needs only the up-set claims "reached from `x`
along `G'`" (`star_le_of_upsets_monotone`). The equality form
(`enduring_eq_iff_star_eq`) is its corollary both ways. Erasure is the order
form's instance at inclusion growth, whose closure is inclusion
(`inclGrowth_star_iff`) and whose up-sets are finite conjunctions of
presence claims (`incl_upset_iff_presence`). No context value is spared:
with no context every monotonicity statement holds vacuously. -/

section Closure

/-- **The up-set test.** Over a context with a value, if for every record
    `x` the claim "reached from `x` along the closure of `G'`" is monotone
    along `G`, then `G`'s closure lies in `G'`'s: the claim holds at `x`,
    is carried along the closure of `G` (`mono_closure`), and so holds
    wherever that closure reaches from `x`. -/
theorem star_le_of_upsets_monotone {R X : Type} [Nonempty X] {G G' : Growth R}
    (h : ∀ x : R, Monotone G fun y (_ : X) => G'.star x y) :
    ∀ w w', G.star w w' → G'.star w w' := by
  intro w w' hs
  obtain ⟨ξ⟩ := ‹Nonempty X›
  exact mono_closure (h w) w w' ξ (Growth.star.refl w) hs

/-- **Monotonicity sees growth only through its closure, as an order.**
    Over a context with a value, every determined claim monotone along `G'`
    is monotone along `G` exactly when the closure of `G` lies in that of
    `G'`. Back, a claim monotone along `G'` is monotone along its closure
    (`mono_closure`), which contains `G`. Forward, the up-set claims along
    `G'` are determined and monotone along `G'`, so monotone along `G`, and
    `star_le_of_upsets_monotone` concludes. -/
theorem enduring_le_iff_star_le {R X : Type} [Nonempty X] (G G' : Growth R) :
    (∀ φ : R → X → Prop, Determined φ → Monotone G' φ → Monotone G φ) ↔
      ∀ w w', G.star w w' → G'.star w w' := by
  refine ⟨fun h => star_le_of_upsets_monotone fun x =>
      h (fun y _ => G'.star x y) (fun _ _ _ => Iff.rfl)
        (fun _ _ _ hy hg => hy.tail hg),
    fun h φ _ hm w w' ξ hφ hg =>
      mono_closure hm w w' ξ hφ (h w w' ((Growth.star.refl w).tail hg))⟩

/-- **Monotonicity sees growth only through its closure.** Over a context
    with a value, two growths make the same determined claims monotone
    exactly when their closures agree: `enduring_le_iff_star_le` in both
    directions. -/
theorem enduring_eq_iff_star_eq {R X : Type} [Nonempty X] (G G' : Growth R) :
    (∀ φ : R → X → Prop, Determined φ → (Monotone G φ ↔ Monotone G' φ)) ↔
      ∀ w w', (G.star w w' ↔ G'.star w w') := by
  constructor
  · intro h w w'
    exact ⟨(enduring_le_iff_star_le G G').mp
        (fun φ hd hm => (h φ hd).mpr hm) w w',
      (enduring_le_iff_star_le G' G).mp
        (fun φ hd hm => (h φ hd).mp hm) w w'⟩
  · intro h φ hd
    exact ⟨(enduring_le_iff_star_le G' G).mpr (fun w w' => (h w w').mpr) φ hd,
      (enduring_le_iff_star_le G G').mpr (fun w w' => (h w w').mp) φ hd⟩

end Closure

/-! ## Coupled growth on the full product collapses onto projected growth

Any reflexive coupled growth `G` on `R × X` induces a projected growth
`pushGrowth G` on `R`. Because a verifier reads only the record's commitment
and completeness holds at every world, soundness along `G` coincides
scheme-by-scheme with decoupled soundness along `pushGrowth G`
(`coupledSound_iff_push`), at every stratum and over every commitment function.
Unrestricted coupled transitions on `R × X` therefore leave the three-factor
characterization intact (applied to `pushGrowth G`); genuinely stepping outside
the product model requires restricting soundness to a proper invariant subset
`Ω ⊂ R × X`, where a record `w'` can exclude some contexts `ξ'` so reflexivity
no longer holds on all of `R × X`. -/

section Coupled

/-- Coupled soundness along a growth relation `G` on `R × X`: accepting at a
    record's commitment forces `φ` at every world `(w', ξ')` reachable from
    some `(w, ξ)` along `G`. -/
def Scheme.CoupledSound {R X : Type} {S : Stratum.{u}} {Comm : Type}
    {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}
    (s : Scheme S eC C φ) (G : Growth (R × X)) : Prop :=
  ∀ w c, s.V (C w) c → ∀ w' ξ ξ', G.grow (w, ξ) (w', ξ') → φ w' ξ'

/-- Coupled verifiability along a reflexive relation `G` on `R × X`. -/
def CoupledVerifiable {R X : Type} (S : Stratum.{u}) {Comm : Type}
    (eC : S.Enc Comm) (C : R → Comm) (G : Growth (R × X)) (φ : R → X → Prop) : Prop :=
  ∃ s : Scheme S eC C φ, s.CoupledSound G

/-- Projected growth on `R` induced by a coupled growth `G` on `R × X`. The
    `w = w'` disjunct preserves reflexivity even when `X` is empty. -/
def pushGrowth {R X : Type} (G : Growth (R × X)) : Growth R where
  grow w w' := w = w' ∨ ∃ ξ ξ', G.grow (w, ξ) (w', ξ')
  refl _ := Or.inl rfl

/-- **Coupled soundness on the full product equals decoupled soundness along
    the projected growth.** Forward: acceptance at `w` with `(w, ξ₁) ↝ (w', ξ₂)`
    yields `φ w' ξ₂`, completeness supplies a certificate accepted at `w'`, and
    reflexivity of `G` at `(w', ξ')` forces `φ w' ξ'` for every `ξ'`. Backward
    is immediate from the witness `(ξ, ξ')`. -/
theorem coupledSound_iff_push {R X : Type} {S : Stratum.{u}} {Comm : Type}
    {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}
    (G : Growth (R × X)) (s : Scheme S eC C φ) :
    s.CoupledSound G ↔ s.Sound (pushGrowth G).grow := by
  refine ⟨fun hs w c hc w' ξ' hpush => ?_,
    fun hs w c hc w' ξ ξ' hG => hs w c hc w' ξ' (Or.inr ⟨ξ, ξ', hG⟩)⟩
  rcases hpush with rfl | ⟨ξ₁, ξ₂, hG⟩
  · exact hs w c hc w ξ' ξ' (G.refl (w, ξ'))
  · obtain ⟨c', hc'⟩ := s.complete w' ξ₂ (hs w c hc w' ξ₁ ξ₂ hG)
    exact hs w' c' hc' w' ξ' ξ' (G.refl (w', ξ'))

/-- **Coupled verifiability on the full product reduces to decoupled
    verifiability along `pushGrowth G`.** Holds at every stratum and over every
    commitment function, with no closure or cohesion assumptions; when `κ` is
    cohesive along `pushGrowth G` and the stratum is admissible, the three-factor
    characterization applies verbatim to `pushGrowth G`. -/
theorem coupledVerifiable_iff_push {R X : Type} (S : Stratum.{u}) {Comm : Type}
    (eC : S.Enc Comm) (C : R → Comm) (G : Growth (R × X)) (φ : R → X → Prop) :
    CoupledVerifiable S eC C G φ ↔ Verifiable S eC C (pushGrowth G).grow φ :=
  ⟨fun ⟨s, hs⟩ => ⟨s, (coupledSound_iff_push G s).mp hs⟩,
   fun ⟨s, hs⟩ => ⟨s, (coupledSound_iff_push G s).mpr hs⟩⟩

end Coupled

/-- **Inclusion is its own closure**: inclusion is reflexive and
    transitive, so a chain of inclusions is an inclusion. -/
theorem inclGrowth_star_iff {w w' : Record Entry} :
    (inclGrowth Entry).star w w' ↔ Incl w w' := by
  refine ⟨fun h => ?_, fun h => (Growth.star.refl w).tail h⟩
  have hm : Monotone (inclGrowth Entry) fun y (_ : Unit) => Incl w y :=
    fun _ _ _ hy hg e he => hg e (hy e he)
  exact mono_closure hm w w' () (incl_refl w) h

/-- **An inclusion up-set is a conjunction of presence claims**: a record
    includes `x` exactly when every entry of `x` is present in it, read at
    any context. -/
theorem incl_upset_iff_presence (x y : Record Entry) (ξ : Context) :
    Incl x y ↔ ∀ e ∈ x, present Context e y ξ := by
  exact Iff.rfl

/-- Inclusion is not antisymmetric: `[e]` includes into `[e, e]` and back. -/
theorem incl_not_antisymm (e : Entry) :
    ∃ w w' : Record Entry, Incl w w' ∧ Incl w' w ∧ w ≠ w' := by
  refine ⟨[e], [e, e], ?_, ?_, ?_⟩
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · simp

/-- The identity commitment to inclusion growth: `Comm := Record`, `C := id`,
    the extension check inclusion itself. -/
def inclIdCommitment : Commitment (inclGrowth Entry) (Record Entry) where
  C := id
  VCProof := Unit
  VC h₀ h _ := Incl h₀ h
  sound _ _ _ h := h
  complete _ _ h := ⟨(), h⟩

/-! ## Presence endures exactly when growth erases nothing

Erasure: over any reflexive growth, every claim that an entry is present
endures exactly when growth never removes an entry, that is, when it is
contained in inclusion (`ErasesNothing`). Erasing nothing is the weakest
condition on growth under which presence endures. Where growth erases, some
presence claim is not monotone: it owes a watcher, and is re-checked as the
record grows. -/

/-- **Growth that erases nothing:** every entry of a record survives every
    step of growth, so the record grows by inclusion or finer. A record whose
    growth satisfies this is a monimograph. Prefix growth is an instance
    (`prefix_erases_nothing`, `Core.Given.AtTheLog`), and inclusion
    growth one by definition (the example at the end of this module);
    growth that may overwrite is not (`overwrite_erases`). -/
def ErasesNothing (G : Growth (Record Entry)) : Prop := ∀ w w', G.grow w w' → Incl w w'

/-- Growth erases nothing exactly when every presence claim is monotone over
    it. The backward direction reads monotonicity at any one context. -/
theorem erases_nothing_iff [Nonempty Context] (G : Growth (Record Entry)) :
    ErasesNothing G ↔ ∀ e, Monotone G (present Context e) :=
  ⟨fun h _ w w' _ he hg => h w w' hg _ he,
   fun h w w' hg => inclGrowth_star_iff.mp
    (star_le_of_upsets_monotone (X := Context) (G := G)
      (G' := inclGrowth Entry)
      (fun x _ _ ξ hy hg' => inclGrowth_star_iff.mpr
        ((incl_upset_iff_presence x _ ξ).mpr fun e he =>
          h e _ _ ξ ((incl_upset_iff_presence x _ ξ).mp
            (inclGrowth_star_iff.mp hy) e he) hg'))
      w w' ((Growth.star.refl w).tail hg))⟩

/-- **Erasure's necessity, at every stratum.** For records growing by any
    reflexive relation `G`, if every claim that an entry is present is
    verifiable along `G` at a stratum `S`, over any commitment function `C`,
    then `G` is contained in inclusion: growth erases nothing. `S` need not be
    closed and `C` need carry no extension proof. Each presence claim is
    monotone by `Verifiable.monotone`, and `erases_nothing_iff`
    reads monotonicity of every presence claim as containment in inclusion. -/
theorem erases_nothing_of_presence_verifiable [Nonempty Context] {S : Stratum.{u}}
    (G : Growth (Record Entry)) {Comm : Type} {eC : S.Enc Comm}
    {C : Record Entry → Comm}
    (h : ∀ e, Verifiable S eC C G.grow (present Context e)) :
    ErasesNothing G :=
  (erases_nothing_iff G).mpr fun e => (h e).monotone

/-- Growth that erases nothing has its closure inside inclusion's: inclusion
    is transitive, so "reached from `w` by inclusion" is monotone along `G`
    and `mono_closure` carries it along every chain. It is the hypothesis
    `enduring_le_iff_star_le` asks of `G` against `inclGrowth`. -/
theorem star_le_of_erasesNothing {G : Growth (Record Entry)}
    (h : ErasesNothing G) :
    ∀ w w', G.star w w' → (inclGrowth Entry).star w w' := fun w w' hs =>
  inclGrowth_star_iff.mpr
    (mono_closure (X := Unit) (ψ := fun y _ => Incl w y)
      (fun _ _ _ hy hg e he => h _ _ hg e (hy e he)) w w' () (incl_refl w) hs)

/-- **Presence endures exactly when growth erases nothing.** For records
    growing by any reflexive relation `G`, over any commitment function `κ`
    cohesive along `G` (a commitment is one, `Commitment.cohesive`), every
    claim that an entry is present has an enduring scheme at the oracle iff
    `G` is contained in inclusion. Necessity is
    `erases_nothing_of_presence_verifiable`, over any function at all.
    Sufficiency is the characterization at the oracle
    (`verifiable_iff_certifiable_monotone`, whose stratum premises the oracle
    meets): a presence claim is certifiable there, its checker reading
    whether the entry occurs, and growth that erases nothing keeps it
    monotone (`erases_nothing_iff`). No extension check enters. A context
    value is needed so that presence can be read at some context: with
    none, every claim verifies vacuously. -/
theorem presence_endures_iff_erases_nothing [Nonempty Context]
    (G : Growth (Record Entry)) {Comm : Type} (κ : Record Entry → Comm)
    (hcoh : Cohesive G κ) :
    ErasesNothing G ↔
      ∀ e, Verifiable oracle () κ G.grow (present Context e) :=
  ⟨fun h e => (non_crossing_hidden_oracle_G κ hcoh _).mpr
      ⟨fun _ _ _ => Iff.rfl,
       (enduring_le_iff_star_le (X := Context) G (inclGrowth Entry)).mpr
         (star_le_of_erasesNothing h) (present Context e) (fun _ _ _ => Iff.rfl)
         fun _ _ _ he hg => hg _ he⟩,
    erases_nothing_of_presence_verifiable G⟩

/-- **A claim positive in presence is monotone wherever growth erases
    nothing.** If adding entries never falsifies `φ`, growth that only ever adds
    entries never does. -/
theorem positive_presence_monotone {G : Growth (Record Entry)} (hG : ErasesNothing G)
    {φ : Claim Entry Context} (hφ : ∀ w w' ξ, Incl w w' → φ w ξ → φ w' ξ) : Monotone G φ :=
  fun w w' ξ h hg => hφ w w' ξ (hG w w' hg) h

/-! ## Growth that overwrites, and a commitment that forgets -/

/-- Growth that may overwrite erases: under total growth, where any record may
    follow any other (`totalGrowth`), `[0]` may be followed by `[]`. -/
theorem overwrite_erases : ¬ ErasesNothing (totalGrowth (Record Nat)) := fun h =>
  absurd (h [0] [] trivial 0 (List.mem_singleton_self 0)) (by simp)

/-- A record that may be overwritten erases: over the identity, which binds
    and so is cohesive along any growth (`cohesive_of_binding`), some
    presence claim does not endure, since `[0]` may be followed by `[]`. -/
theorem overwrite_presence_not_verifiable :
    ¬ ∀ e : Nat, Verifiable oracle () (id : Record Nat → Record Nat)
      (totalGrowth (Record Nat)).grow (present Bool e) := fun h =>
  absurd ((presence_endures_iff_erases_nothing (totalGrowth (Record Nat)) id
    (cohesive_of_binding _ fun _ _ h => h)).mpr h
    [0] [] trivial 0 (List.mem_singleton_self 0)) (by simp)

/-- A commitment to inclusion growth that keeps only which entries occur,
    forgetting order and multiplicity. -/
def factSet (E : Type) : Commitment (inclGrowth E) (E → Prop) where
  C w := fun e => e ∈ w
  VCProof := Unit
  VC h₀ h _ := ∀ e, h₀ e → h e
  sound _ _ _ h := h
  complete _ _ h := ⟨(), h⟩

/-- **A commitment to inclusion growth need not bind**: `[e]` and `[e, e]` have
    the same entries. -/
theorem factSet_not_injective {E : Type} (e : E) :
    (factSet E).C [e] = (factSet E).C [e, e] ∧ ([e] : List E) ≠ [e, e] := by
  refine ⟨funext fun x => propext ?_, by simp⟩
  simp [factSet]

end Factoring

/-! ## An instance

Inclusion growth erases nothing, by definition: a fact base is a
monimograph. Growth by appending is the log's case
(`Factoring.prefix_erases_nothing`). -/

example : Factoring.ErasesNothing (Factoring.inclGrowth Nat) := fun _ _ h => h
