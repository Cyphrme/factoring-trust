import Core.Foundation.Characterization

/-!
# Core.Given.Cohesion — the commitment function, as the given

**Rank: the given (1).** It reads the foundation: cohesion, the pullback and
the closure of growth (`Cohesive`, `verifiable_iff_pullback`,
`mono_closure`, `discrete_star_iff`, all in
`Core.Foundation.Characterization`) and certifiability at the oracle
(`oracle_certifiable_iff`). What it contributes is the commitment function, a
component of the instance but not one of the three parameters (it moves no
verdict among admissible maps, `verdictAt_commitment_invariant`), read by the
verdicts it permits at the oracle: what the function must be for the
characterization to hold, as a property of the function and not of the
claim. Incompressibility
(`binding_of_uniform_snapshot`) is a corollary of the kernel invariant's
necessity half (`snapshot_kernel_necessity`) at the identity; the other
results are theorems, and `Core.Given.AtTheLog` reads them at the log.

What the verdict asks of the commitment function is cohesion along the reach
(`Cohesive`): records it identifies are joined by the closure of growth.
This module reads that grant off the verdicts. Along equality it is binding
(`Binding`, `cohesive_discrete_iff_binding`), and binding gives cohesion
along every growth (`cohesive_of_binding`). At the oracle it is exactly what
every determined monotone claim needs (`oracle_cohesive_iff`,
`cohesive_of_uniform_oracle`), and a snapshot verifier for every determined
claim forces binding (`binding_of_uniform_snapshot`); a snapshot verifier
sees the function only through its kernel (`snapshot_kernel_necessity`,
`snapshot_eq_iff_kernel_eq`). A failure of the verifier that reads no
extension check exhibits a pair the closure does not join
(`noncohesive_pair_of_failure`).
-/

namespace Factoring

universe u

variable {R X Comm : Type}

/-- `C` is binding: equal commitments force equal records. Named so a
    binding hypothesis has a head to register, instead of standing as a
    bare `∀ w w', C w = C w' → w = w'`. -/
def Binding {R Comm : Type} (C : R → Comm) : Prop := ∀ w w', C w = C w' → w = w'

/-- **A binding function is cohesive along every growth**: records it
    identifies are equal, and the closure of growth joins a record to
    itself. -/
theorem cohesive_of_binding (G : Growth R) {κ : R → Comm} (hb : Binding κ) :
    Cohesive G κ :=
  fun w w' h => hb w w' h ▸ .refl w

/-- **Cohesion is necessary at the oracle**, along any reach. Over a context
    with a value, if every determined claim monotone along `G` verifies along
    `G` at the oracle over `κ`, then `κ` is cohesive along `G`: the records
    the closure reaches from a record `x` form a determined claim monotone
    along `G`, it verifies, so its pullback form
    (`verifiable_iff_pullback`, necessity half) reads it off the committed
    value, and a record `κ` identifies with `x` lies in it. Only the
    necessity half of the pullback is used, so the statement charges no
    construction of a verifier. It is `oracle_cohesive_iff`'s forward
    half. -/
theorem cohesive_of_uniform_oracle [Nonempty X] (G : Growth R) (κ : R → Comm)
    (h : ∀ φ : R → X → Prop, Determined φ → Monotone G φ →
      Verifiable (oracle : Stratum.{u}) PUnit.unit κ G.grow φ) :
    Cohesive G κ := by
  intro x y hxy
  obtain ⟨ξ⟩ := ‹Nonempty X›
  obtain ⟨ψ, -, hφ, -⟩ :=
    (verifiable_iff_pullback G κ (fun y (_ : X) => G.star x y)).mp
    (h _ (fun _ _ _ => Iff.rfl) fun _ _ _ hs hg => hs.tail hg)
  exact (hφ y ξ).mpr (hxy ▸ (hφ x ξ).mp (Growth.star.refl x))

/-- **At the oracle, cohesion is exactly what the verdict asks.** Over a
    context with at least one value, every determined claim monotone along
    `G` verifies along `G` at the oracle over the commitment function `κ`
    exactly when `κ` is cohesive. Back, a monotone claim holds along the
    closure of growth (`mono_closure`), so it agrees on records `κ`
    identifies, and at the oracle a determined claim read off the committed
    value is certifiable; `verifiable_iff_pullback` then gives the verifier.
    Forward, the records the closure reaches from a given record form a
    determined monotone claim; it verifies, so it is read off the committed
    value, and the given record's fibre-mates lie in it. A context is needed
    only to read that claim at some context: with none, every claim verifies
    vacuously. No extension check enters either direction. -/
theorem oracle_cohesive_iff [Nonempty X] (G : Growth R) (κ : R → Comm) :
    (∀ φ : R → X → Prop, Determined φ → Monotone G φ →
        Verifiable (oracle : Stratum.{u}) PUnit.unit κ G.grow φ) ↔
      Cohesive G κ := by
  refine ⟨cohesive_of_uniform_oracle G κ, ?_⟩
  · intro hcoh φ hd hm
    refine (verifiable_iff_pullback G κ φ).mpr
      ⟨fun h _ => ∃ w, κ w = h ∧ ∀ ξ, φ w ξ,
        ⟨Unit, PUnit.unit, fun h _ => ∃ w, κ w = h ∧ ∀ ξ, φ w ξ, trivial,
          fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun w ξ => ⟨fun hw => ⟨w, rfl, fun ξ' => (hd w ξ ξ').mp hw⟩, ?_⟩, hm⟩
    rintro ⟨w', hκ, hall⟩
    exact mono_closure hm w' w ξ (hall ξ) (hcoh w' w hκ)

/-- **A snapshot verifier over `κ` sees no further than `κ`'s kernel**, at
    the oracle. Over a context with a value, if for every record `x₀` the
    claim "the record shares `κ'`'s value with `x₀`" verifies as a snapshot
    over `κ`, then records `κ` identifies, `κ'` identifies too: the claim's
    pullback form along `κ` (`verifiable_iff_pullback` at `discrete R`,
    necessity half) reads it off `κ`'s value, so two records with one
    `κ`-value give it one truth value, and at `x₀ := w` it holds of `w`.
    Only the pullback's necessity half is used. -/
theorem snapshot_kernel_necessity [Nonempty X] {Comm' : Type} (κ : R → Comm)
    (κ' : R → Comm')
    (h : ∀ x₀ : R, Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq
      (fun w (_ : X) => κ' w = κ' x₀)) :
    ∀ w w', κ w = κ w' → κ' w = κ' w' := by
  intro w w' e
  obtain ⟨ξ⟩ := ‹Nonempty X›
  obtain ⟨ψ, -, hφ, -⟩ := (verifiable_iff_pullback (discrete R) κ _).mp (h w)
  exact ((hφ w' ξ).mpr (e ▸ (hφ w ξ).mp rfl)).symm

/-- **The snapshot verdicts at the oracle are exactly the kernel.** Over a
    context with a value, two commitment functions give every claim the same
    snapshot verdict at the oracle exactly when they identify the same
    records. Forward is `snapshot_kernel_necessity` both ways, its
    hypothesis supplied by the fibre claims, which verify over the
    function whose kernel they read. Back, a snapshot claim at the oracle is
    one read off the committed value with no context (`verifiable_iff_pullback`
    at `discrete R`), and two functions with one kernel read off the same
    claims. So at the oracle the commitment function is seen only through its
    kernel; at a bounded stratum two functions with one kernel may still
    differ in what the stratum computes. -/
theorem snapshot_eq_iff_kernel_eq [Nonempty X] {Comm' : Type} (κ : R → Comm)
    (κ' : R → Comm') :
    (∀ φ : R → X → Prop,
        Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq φ ↔
          Verifiable (oracle : Stratum.{u}) PUnit.unit κ' Eq φ) ↔
      ∀ w w', (κ w = κ w' ↔ κ' w = κ' w') := by
  have fibre : ∀ {A : Type} (a : R → A) (x₀ : R),
      Verifiable (oracle : Stratum.{u}) PUnit.unit a Eq
        (fun w (_ : X) => a w = a x₀) :=
    fun a x₀ => (verifiable_iff_pullback (discrete R) a _).mpr
      ⟨fun h _ => h = a x₀, ⟨Unit, PUnit.unit, fun h _ => h = a x₀, trivial,
        fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun _ _ => Iff.rfl, fun _ _ _ hφ hg => hg ▸ hφ⟩
  have transfer : ∀ {A B : Type} (a : R → A) (b : R → B),
      (∀ w w', b w = b w' → a w = a w') → ∀ φ : R → X → Prop,
      Verifiable (oracle : Stratum.{u}) PUnit.unit a Eq φ →
        Verifiable (oracle : Stratum.{u}) PUnit.unit b Eq φ := by
    intro A B a b K φ hv
    obtain ⟨ψ, -, hφ, -⟩ := (verifiable_iff_pullback (discrete R) a φ).mp hv
    refine (verifiable_iff_pullback (discrete R) b φ).mpr
      ⟨fun h _ => ∃ w, b w = h ∧ ψ (a w) (),
        ⟨Unit, PUnit.unit, fun h _ => ∃ w, b w = h ∧ ψ (a w) (), trivial,
          fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun w ξ => ⟨fun h => ⟨w, rfl, (hφ w ξ).mp h⟩, ?_⟩,
        fun _ _ _ hφ hg => hg ▸ hφ⟩
    rintro ⟨w', hb, hψ⟩
    exact (hφ w ξ).mpr (K w' w hb ▸ hψ)
  refine ⟨fun H w w' =>
    ⟨snapshot_kernel_necessity κ κ' (fun x₀ => (H _).mpr (fibre κ' x₀)) w w',
      snapshot_kernel_necessity κ' κ (fun x₀ => (H _).mp (fibre κ x₀)) w w'⟩,
    fun K φ => ⟨transfer κ κ' (fun w w' e => (K w w').mpr e) φ,
      transfer κ' κ (fun w w' e => (K w w').mp e) φ⟩⟩

/-- **Incompressibility: a snapshot verifier for every determined claim
    forces binding.** Over a context with a value, if every determined claim
    verifies as a snapshot at the oracle over `κ`, then `κ` binds: the fibre
    claims of the identity, "the record is `x₀`", are determined, so they
    verify, and `snapshot_kernel_necessity` at `κ' := id` makes `κ`'s
    kernel lie in equality. It is the kernel invariant's necessity half at
    the identity, and so charges only the pullback's necessity half. -/
theorem binding_of_uniform_snapshot [Nonempty X] (κ : R → Comm)
    (h : ∀ φ : R → X → Prop, Determined φ →
      Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq φ) :
    Binding κ :=
  snapshot_kernel_necessity κ id fun _ => h _ fun _ _ _ => Iff.rfl

/-- **At the frozen record, cohesion is binding.** A commitment function is
    cohesive along the discrete growth exactly when it is injective: the
    closure of the discrete growth is equality (`discrete_star_iff`), so
    records it identifies are joined by that closure exactly when they are
    equal. Cohesion is thus one condition at both reaches, the first grant,
    and at equality it is binding; along growth a commitment with an exact
    extension check supplies it (`Commitment.cohesive`). Read at `discrete R`,
    `characterization_cohesive` is the snapshot leg over a binding
    commitment function, and `oracle_cohesive_iff` is Incompressibility at
    the frozen record: over a context with a value, every determined claim
    verifies at the oracle along equality exactly when the commitment
    function binds. -/
theorem cohesive_discrete_iff_binding (κ : R → Comm) :
    Cohesive (discrete R) κ ↔ Binding κ := by
  exact ⟨fun h w w' e => discrete_star_iff.mp (h w w' e),
    fun h w w' e => discrete_star_iff.mpr (h w w' e)⟩

/-- **A failure of the verifier that reads no extension check exhibits a
    non-cohesive pair.** The verifier the cohesive characterization builds
    (`characterization_cohesive`) takes a certificate `(x₀, t)` and accepts
    it at the committed value `κ x` when `t` checks the claim at `x₀` and
    `κ x₀ = κ x`. Suppose it accepts, `x` grows into `x'`, and the claim,
    monotone along `G`, fails at `x'`. Then `x₀` and `x` are a pair `κ`
    identifies that the closure of growth does not join: had `x₀` reached
    `x`, the claim checked at `x₀` would hold at `x` (`mono_closure`) and
    then at `x'`. The pair is read off the certificate and the present
    record, so a failure of cohesion is as checkable as a failure of an
    exact extension check (`enduring_sound_or_distinguishable_collision`);
    at a log, where cohesion is binding (`prefix_cohesive_iff_binding`), it
    is an ordinary collision. -/
theorem noncohesive_pair_of_failure {G : Growth R} {W : Type} (κ : R → Comm)
    {Chk : R → W → Prop} {φ : R → X → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (hm : Monotone G φ) (x₀ x x' : R) (t : W) (ξ : X)
    (hacc : Chk x₀ t ∧ κ x₀ = κ x) (hg : G.grow x x') (hfail : ¬ φ x' ξ) :
    κ x₀ = κ x ∧ ¬ G.star x₀ x := by
  obtain ⟨ht, hκ⟩ := hacc
  refine ⟨hκ, fun hs => hfail ?_⟩
  exact hm x x' ξ (mono_closure hm x₀ x ξ ((hChk x₀ ξ).mpr ⟨t, ht⟩) hs) hg

end Factoring
