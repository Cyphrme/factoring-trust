import Core.Foundation.Representation
import Core.Maps.Reindex
import Core.Given.Erasure
import Core.Maps.Formers

/-!
# Core.Maps.Exits — the exits: repairs, once and as-of, admission

**Rank: maps (2).** It reads the foundation: the legs (`Verifiable.determined`,
`Verifiable.monotone`, `Verifiable.certifiable`), the closure of growth
(`Growth.star`, `mono_closure`) and the hidden line of the representation
theorem at the oracle (`non_crossing_hidden_oracle_G`); the given, Erasure's
presence claims (`positive_presence_monotone`, `Core.Given.Erasure`); and
the formers (`Core.Maps.Formers`) and image (`Core.Maps.Reindex`). It
contributes the
exits, the maps that move a claim out of a failed condition's class: the
repairs, the best exits on either side, ◆ as the reflection into the monotone
claims, the as-of restriction and its uniform pins, the conditions' stability
under all four formers (`conditions_stable_formers`), the normal form
(`cert_mono_eq_once`), and Write-once at the two modes of admission. Refutation
(`refuted_verifiable`, `asOfStar_verifiable`) is a corollary: the as-of
exit read at the hidden oracle line, with presence claims positive in
presence monotone. `once_graph_necessary` is a necessity witness; the rest are
theorems.

A failure of verification is repaired in one of two ways or not at all: change
the failing condition's own coordinate, or change the claim into that
condition's class (`repair_determination`, `repair_monotone`,
`repair_certifiable`). Each lemma says that a verifying setting which keeps
the condition's coordinate, whatever the other two, verifies only claims in
the condition's class: two repairs, or trust owed.

**The repairs.** The witness and the watcher are repaired by fixing a
coordinate of the claim, the context or the record, and the repair is
uniform: the claim read over every value of that coordinate at once stays in
the class (`UniformPin`; `uniformPin_witness`, `asOf_joint_monotone`). Each
also has a best repair from either side (`det_above`, `det_below`,
`mono_above`, `mono_below`). At the computable stratum, the voucher is
repaired by the same record pin only anchor by anchor: read over every anchor
at once, the pinned claim is not certifiable, so choosing the checker at each
anchor is the voucher's judgment (`Effective.Pins`). It has no best repair
(`Effective.NoBestRepair`).

## The closure of growth

Growth is reflexive and need not be transitive. Its reflexive-transitive
closure (`Growth.star`, transitive by `star_trans`, in
`Core.Foundation.Model`) has the same monotone claims (`mono_closure`),
so ◆ and the as-of claims taken along it are monotone over every growth,
with no transitivity assumed.

* **The best repairs.** Determination's are the claim read for some context
  above and for every context below; monotonicity's are ◆, "has held",
  above and "holds from here on" below.
* **Once, written ◆** (`once`), is "has held" under the name the calculus
  (`Core.Maps.Calculus`) builds terms from. It is past-time LTL's "once"
  (K. Havelund and G. Roşu, *Synthesizing monitors for safety properties*,
  TACAS 2002, §3), read over any growth rather than along a trace. It is
  the reflector onto the monotone claims, left adjoint to their inclusion
  (`once_least`); it never loses determination (`once_determined`) or, at a
  closed stratum whose closure of growth has a certifiable graph,
  certifiability given the context (`once_certifiableGiven`), a hypothesis
  that cannot be dropped (`once_graph_necessary`). Over well-founded strict
  growth, a monotone claim's generating sets, those `A` with `◆A = φ`, form
  the interval `[min φ, φ]` (`anchors_interval`), prefix growth's strict
  closure being well founded (`Core.Maps.AtTheLog`).
* **The formers.** The conditions are stable under `∧`, `∨`, `¬` and ◆,
  each under its own premise (`conditions_stable_formers`).
* **The as-of restriction.** Pinning a claim to an anchor record along the
  closure (`asOfStar`) makes it monotone over every growth; it is the least
  monotone claim agreeing with the claim at the anchor (`asOfStar_least`,
  `asOfStar_at_anchor`), and every monotone claim is the union of its as-of
  restrictions (`monotone_basis`). The as-of repair needs no transitivity,
  and it holds over growth that erases (`asOfStar_verifiable`). Along the
  growth itself (`asOfAlong`) the restriction is monotone over a transitive
  growth (`asOfAlong_monotone`), where it has the same least property
  (`asOfAlong_least`).
* **A claim is certifiable from the record and monotone, so verifiable,
  exactly when it is ◆ of a claim certifiable from the record**
  (`cert_mono_eq_once`, through `image_certifiable`), at a closed stratum
  where the closure's graph is certifiable.

## Refutation

Once the record has grown from the anchor, no entry moves an as-of verdict,
over every growth (`asOfStar_verifiable`, through `asOf_joint_monotone`).
Over growth that erases nothing, that an entry and a refutation of it are
both recorded is an enduring claim (`refuted_verifiable`).
-/

namespace Factoring

universe u

variable {R X : Type} {S : Stratum.{u}}

/-! ## Two exits, or trust owed -/

/-- **The determination face, as an exit.** With the context hidden, at any
    stratum, commitment function and reflexive reach, a verified claim is
    determined.
    So an undetermined claim is exited only by recording the context or by a
    determined replacement claim. -/
theorem repair_determination {φ : R → X → Prop} (hnd : ¬ Determined φ) {T : Stratum.{u}}
    {Comm : Type} (e : T.Enc Comm) (C : R → Comm) {reach : R → R → Prop}
    (hrefl : Reflexive reach) (φ' : R → X → Prop) (h : Verifiable T e C reach φ') :
    Determined φ' ∧ φ' ≠ φ :=
  ⟨h.determined hrefl, fun he => hnd (he ▸ h.determined hrefl)⟩

/-- **The endurance face, as an exit.** With the growth `G` kept, at any
    stratum and commitment function, the context hidden or recorded, a
    verified claim is monotone over `G`. -/
theorem repair_monotone {G : Growth R} {φ : R → X → Prop} (hnm : ¬ Monotone G φ)
    {T : Stratum.{u}} {Comm : Type} (e : T.Enc Comm) (C : R → Comm)
    {Comm' : Type} (e' : T.Enc Comm') (C' : R × X → Comm') (φ' : R → X → Prop) :
    (Verifiable T e C G.grow φ' → Monotone G φ' ∧ φ' ≠ φ) ∧
    (Verifiable T e' C' (withCtx G).grow (recorded φ') → Monotone G φ' ∧ φ' ≠ φ) :=
  ⟨fun h => ⟨h.monotone, fun he => hnm (he ▸ h.monotone)⟩,
   fun h => have hm := monotone_recorded_iff.mp h.monotone
     ⟨hm, fun he => hnm (he ▸ hm)⟩⟩

/-- **The certifiability face, as an exit.** With the stratum `S` kept,
    closed, at any admissible commitment function and reflexive reach, the
    context hidden or recorded, a verified claim is certifiable given the
    context. -/
theorem repair_certifiable (hS : S.Closed) {eR : S.Enc R} {eX : S.Enc X}
    {φ : R → X → Prop} (hng : ¬ CertifiableGiven S eR eX φ) (φ' : R → X → Prop) :
    (∀ {Comm : Type} (e : S.Enc Comm) (C : R → Comm) {reach : R → R → Prop},
      S.Fn eR e C → (∀ w, reach w w) → Verifiable S e C reach φ' →
        CertifiableGiven S eR eX φ' ∧ φ' ≠ φ) ∧
    (∀ {Comm : Type} (e : S.Enc Comm) (C : R × X → Comm) {reach : R × X → R × X → Prop},
      S.Fn (S.prod eR eX) e C → (∀ p, reach p p) → Verifiable S e C reach (recorded φ') →
        CertifiableGiven S eR eX φ' ∧ φ' ≠ φ) := by
  refine ⟨fun {_} e C {_} hC hrefl h => ?_, fun {_} e C {_} hC hrefl h => ?_⟩
  · have hg := ((certifiable_iff_det_given_at hS eX).mp (h.certifiable hS hC hrefl)).2
    exact ⟨hg, fun he => hng (he ▸ hg)⟩
  · have hg : CertifiableGiven S eR eX φ' := h.certifiable hS hC hrefl
    exact ⟨hg, fun he => hng (he ▸ hg)⟩

/-! ## Once, written ◆

`once G φ`, written ◆φ, is true now exactly when `φ` held at some record the
current one grew from along the closure of growth. It is the left adjoint
to the inclusion of the monotone claims into every claim (`once_least`):
the least monotone claim `φ` implies. A monotone claim is its
own ◆ (`once_of_monotone`), so ◆ is idempotent, and ◆ never loses
determination (`once_determined`) or certifiability given the context, at a
closed stratum whose closure of growth has a certifiable graph
(`once_certifiableGiven`) — a hypothesis that cannot be dropped
(`once_graph_necessary`): without it, ◆ of the equality claim would certify
the graph itself. -/

/-- ◆: true now when `φ` held at some record the current one grew from. -/
def once (G : Growth R) (φ : R → X → Prop) : R → X → Prop := image G.star φ

theorem once_monotone (G : Growth R) (φ : R → X → Prop) : Monotone G (once G φ) :=
  fun _ _ _ ⟨w₀, hr, h⟩ hg => ⟨w₀, hr.tail hg, h⟩

theorem le_once (G : Growth R) {φ : R → X → Prop} {w : R} {ξ : X} (h : φ w ξ) :
    once G φ w ξ := ⟨w, .refl w, h⟩

/-- ◆ is left adjoint to the inclusion of the monotone claims. -/
theorem once_least (G : Growth R) {φ ψ : R → X → Prop} (hψ : Monotone G ψ)
    (hle : ∀ w ξ, φ w ξ → ψ w ξ) : ∀ w ξ, once G φ w ξ → ψ w ξ :=
  fun _ ξ ⟨w₀, hr, h⟩ => mono_closure hψ w₀ _ ξ (hle w₀ ξ h) hr

theorem once_of_monotone (G : Growth R) {φ : R → X → Prop} (hm : Monotone G φ) :
    once G φ = φ :=
  funext fun w => funext fun ξ => propext
    ⟨once_least G hm (fun _ _ h => h) w ξ, le_once G⟩

theorem once_determined (G : Growth R) {φ : R → X → Prop} (hφ : Determined φ) :
    Determined (once G φ) :=
  fun _ ξ ξ' => ⟨fun ⟨w₀, hr, h⟩ => ⟨w₀, hr, (hφ w₀ ξ ξ').mp h⟩,
    fun ⟨w₀, hr, h⟩ => ⟨w₀, hr, (hφ w₀ ξ ξ').mpr h⟩⟩

variable (eR : S.Enc R) (eX : S.Enc X)

/-- ◆ keeps certifiability given the context, at a closed stratum whose
    closure of growth has a certifiable graph: the certificate is the
    earlier record, its certificate, and the closure's (the construction of
    `image_certifiable`, read given the context). -/
theorem once_certifiableGiven (hS : S.Closed) {G : Growth R}
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => G.star p.1 p.2))
    {φ : R → X → Prop} (hφ : CertifiableGiven S eR eX φ) :
    CertifiableGiven S eR eX (once G φ) := by
  obtain ⟨W, eW, Chk, hChk, hiff⟩ := hφ
  obtain ⟨V, eV, ChkR, hChkR, hiffR⟩ := hG
  refine ⟨R × W × V, S.prod eR (S.prod eW eV),
    fun p c => Chk (c.1, p.2) c.2.1 ∧ ChkR (c.1, p.1) c.2.2, ?_, fun p _ => ?_⟩
  · have p21 : S.Fn (S.prod (S.prod eR eX) (S.prod eR (S.prod eW eV))) eR
        (fun p : (R × X) × (R × W × V) => p.2.1) := hS.fn_comp hS.fn_fst hS.fn_snd
    have p12 : S.Fn (S.prod (S.prod eR eX) (S.prod eR (S.prod eW eV))) eX
        (fun p : (R × X) × (R × W × V) => p.1.2) := hS.fn_comp hS.fn_snd hS.fn_fst
    have p11 : S.Fn (S.prod (S.prod eR eX) (S.prod eR (S.prod eW eV))) eR
        (fun p : (R × X) × (R × W × V) => p.1.1) := hS.fn_comp hS.fn_fst hS.fn_fst
    have p221 : S.Fn (S.prod (S.prod eR eX) (S.prod eR (S.prod eW eV))) eW
        (fun p : (R × X) × (R × W × V) => p.2.2.1) :=
      hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)
    have p222 : S.Fn (S.prod (S.prod eR eX) (S.prod eR (S.prod eW eV))) eV
        (fun p : (R × X) × (R × W × V) => p.2.2.2) :=
      hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)
    exact hS.dec_and
      (hS.dec_comp (f := fun p : (R × X) × (R × W × V) => ((p.2.1, p.1.2), p.2.2.1)) hChk
        (hS.fn_pair (hS.fn_pair p21 p12) p221))
      (hS.dec_comp (f := fun p : (R × X) × (R × W × V) => ((p.2.1, p.1.1), p.2.2.2)) hChkR
        (hS.fn_pair (hS.fn_pair p21 p11) p222))
  · obtain ⟨w, ξ⟩ := p
    constructor
    · rintro ⟨w₀, hr, h⟩
      obtain ⟨t, ht⟩ := (hiff (w₀, ξ) ()).1 h
      obtain ⟨t', ht'⟩ := (hiffR (w₀, w) ()).1 hr
      exact ⟨(w₀, t, t'), ht, ht'⟩
    · rintro ⟨⟨w₀, t, t'⟩, ht, ht'⟩
      exact ⟨w₀, (hiffR (w₀, w) ()).2 ⟨t', ht'⟩, (hiff (w₀, ξ) ()).2 ⟨t, ht⟩⟩

/-- **◆'s hypothesis cannot be dropped.** If ◆ keeps the equality claim's
    certifiability given the context, the closure of growth's graph is
    certifiable: `once_certifiableGiven`'s hypothesis is not a proof artifact
    but the fact itself, read backwards at the equality claim. -/
theorem once_graph_necessary (hS : S.Closed) (G : Growth R)
    (hEq : CertifiableGiven S eR eR (fun (w ξ : R) => w = ξ))
    (hpres : CertifiableGiven S eR eR (fun (w ξ : R) => w = ξ) →
      CertifiableGiven S eR eR (once G (fun (w ξ : R) => w = ξ))) :
    Certifiable S (S.prod eR eR) (fun p (_ : Unit) => G.star p.1 p.2) := by
  obtain ⟨W, eW, Chk, hChk, hiff⟩ := hpres hEq
  -- read the certificate at the swapped pair
  have fswap : S.Fn (S.prod (S.prod eR eR) eW) (S.prod (S.prod eR eR) eW)
      (fun p : (R × R) × W => ((p.1.2, p.1.1), p.2)) :=
    hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_snd hS.fn_fst) (hS.fn_comp hS.fn_fst hS.fn_fst))
      hS.fn_snd
  refine ⟨W, eW, fun p t => Chk (p.2, p.1) t, hS.dec_comp hChk fswap, fun p _ => ?_⟩
  have := hiff (p.2, p.1) ()
  refine Iff.trans ?_ this
  constructor
  · intro h; exact ⟨p.1, h, rfl⟩
  · rintro ⟨w₀, hs, rfl⟩; exact hs

/-- **The conditions are stable under the formers**, each former under its
    own premise. At a profile that holds of each argument: `∧` keeps the
    meet at a closed stratum (`Profile.Holds.and`); `∨` keeps the meet where
    the stratum's checkers over the record and the context combine
    (`Profile.Holds.or`); `¬` keeps `Profile.neg`, determination alone, at
    every stratum (`Profile.Holds.not`). ◆ lands in the monotone claims over
    every growth (`once_monotone`), keeps determination (`once_determined`),
    and keeps certifiability given the context at a closed stratum whose
    closure of growth has a certifiable graph (`once_certifiableGiven`).
    Stated once, over no host: the calculus's soundness (`Term.sound`) is
    this read along a term. -/
theorem conditions_stable_formers (G : Growth R) :
    (S.Closed → ∀ (a b : Profile) (φ ψ : R → X → Prop),
      Profile.Holds eR eX G a φ → Profile.Holds eR eX G b ψ →
        Profile.Holds eR eX G (a.meet b) (Claim.and φ ψ)) ∧
    (CertifiableOr S (S.prod eR eX) → ∀ (a b : Profile) (φ ψ : R → X → Prop),
      Profile.Holds eR eX G a φ → Profile.Holds eR eX G b ψ →
        Profile.Holds eR eX G (a.meet b) (Claim.or φ ψ)) ∧
    (∀ (a : Profile) (φ : R → X → Prop),
      Profile.Holds eR eX G a φ → Profile.Holds eR eX G a.neg (Claim.not φ)) ∧
    (∀ φ : R → X → Prop, Monotone G (once G φ)) ∧
    (∀ φ : R → X → Prop, Determined φ → Determined (once G φ)) ∧
    (S.Closed →
      Certifiable S (S.prod eR eR) (fun p (_ : Unit) => G.star p.1 p.2) →
      ∀ φ : R → X → Prop, CertifiableGiven S eR eX φ →
        CertifiableGiven S eR eX (once G φ)) :=
  ⟨fun hS _ _ _ _ => Profile.Holds.and hS,
   fun hOr _ _ _ _ => Profile.Holds.or hOr,
   fun _ _ => Profile.Holds.not, once_monotone G,
   fun _ => once_determined G,
   fun hS hG _ => once_certifiableGiven eR eX hS hG⟩

/-! ## The generating sets

A **generating set** of a monotone claim `φ` is one whose ◆ is `φ`. Over
well-founded strict growth, every record of `φ` sits above a *minimal* one —
no strictly earlier record also satisfies `φ` there (`minimal_below`) — and
the generating sets form the interval `[min φ, φ]` (`anchors_interval`): `φ`
itself is the greatest (◆ of a claim can never exceed it), and the minimal
records the least (dropping any of them loses a record ◆ must still cover).
Prefix growth's strict closure is well founded, by the record's length
(`prefix_strict_wf`, `Core.Maps.AtTheLog`). -/

/-- The minimal records of `φ`: those no strictly earlier record satisfies
    `φ` below (in the same context). -/
def minimal (G : Growth R) (φ : R → X → Prop) : R → X → Prop :=
  fun w ξ => φ w ξ ∧ ∀ w', G.star w' w → φ w' ξ → w' = w

/-- Strict growth: grown to, by the closure, and different. -/
def StrictStar (G : Growth R) (w' w : R) : Prop := G.star w' w ∧ w' ≠ w

/-- Over well-founded strict growth, every record of `φ` sits above a minimal one. -/
theorem minimal_below {G : Growth R} (hwf : WellFounded (StrictStar G)) (φ : R → X → Prop) :
    ∀ w ξ, φ w ξ → ∃ w₀, G.star w₀ w ∧ minimal G φ w₀ ξ := by
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro ξ hφ
    by_cases hmin : ∀ w', G.star w' w → φ w' ξ → w' = w
    · exact ⟨w, .refl w, hφ, hmin⟩
    · have : ∃ w', G.star w' w ∧ φ w' ξ ∧ w' ≠ w := by
        refine Classical.byContradiction fun hno => hmin fun w' hs hφ' => ?_
        exact Classical.byContradiction fun hne => hno ⟨w', hs, hφ', hne⟩
      obtain ⟨w', hs, hφ', hne⟩ := this
      obtain ⟨w₀, hs₀, hm₀⟩ := ih w' ⟨hs, hne⟩ ξ hφ'
      exact ⟨w₀, star_trans hs₀ hs, hm₀⟩

/-- **The generating sets form an interval.** Over well-founded strict
    growth, for monotone `φ`: `◆A = φ` exactly when `min φ ≤ A ≤ φ`. So `φ`
    is the greatest generating set and `min φ` the least. -/
theorem anchors_interval {G : Growth R} (hwf : WellFounded (StrictStar G)) {φ : R → X → Prop}
    (hm : Monotone G φ) (A : R → X → Prop) :
    (∀ w ξ, once G A w ξ ↔ φ w ξ) ↔
      ((∀ w ξ, minimal G φ w ξ → A w ξ) ∧ (∀ w ξ, A w ξ → φ w ξ)) := by
  constructor
  · intro hA
    refine ⟨fun w ξ ⟨hφ, hmin⟩ => ?_, fun w ξ ha => (hA w ξ).mp (le_once G ha)⟩
    obtain ⟨w₀, hs, ha⟩ := (hA w ξ).mpr hφ
    have hφ₀ : φ w₀ ξ := (hA w₀ ξ).mp (le_once G ha)
    rw [← hmin w₀ hs hφ₀]; exact ha
  · rintro ⟨hlo, hhi⟩ w ξ
    refine ⟨once_least G hm hhi w ξ, fun hφ => ?_⟩
    obtain ⟨w₀, hs, hmin⟩ := minimal_below hwf φ w ξ hφ
    exact ⟨w₀, hs, hlo w₀ ξ hmin⟩

/-! ## The best repairs, from either side -/

/-- **Determination's best repair from above**: the claim read for some
    context. It is determined, it contains the claim, and it is below every
    determined claim containing the claim. -/
theorem det_above (φ : R → X → Prop) :
    Determined (fun w (_ : X) => ∃ ξ', φ w ξ') ∧ (∀ w ξ, φ w ξ → ∃ ξ', φ w ξ') ∧
    ∀ ψ : R → X → Prop, Determined ψ → (∀ w ξ, φ w ξ → ψ w ξ) →
      ∀ w ξ, (∃ ξ', φ w ξ') → ψ w ξ :=
  ⟨fun _ _ _ => Iff.rfl, fun _ ξ h => ⟨ξ, h⟩,
   fun _ hd hle w ξ ⟨ξ', h⟩ => (hd w ξ' ξ).1 (hle w ξ' h)⟩

/-- **Determination's best repair from below**: the claim read for every
    context. -/
theorem det_below (φ : R → X → Prop) :
    Determined (fun w (_ : X) => ∀ ξ', φ w ξ') ∧ (∀ w ξ, (∀ ξ', φ w ξ') → φ w ξ) ∧
    ∀ ψ : R → X → Prop, Determined ψ → (∀ w ξ, ψ w ξ → φ w ξ) →
      ∀ w ξ, ψ w ξ → ∀ ξ', φ w ξ' :=
  ⟨fun _ _ _ => Iff.rfl, fun _ ξ h => h ξ,
   fun _ hd hle w ξ h ξ' => hle w ξ' ((hd w ξ ξ').1 h)⟩

/-! ## Leaf exhaustion: the undominated one-error admission rules

A record shows the steps an artifact's closure took, never the rule that
admitted them, so whether admission reads as entailed (every compatible ξ)
or as unrefuted (some compatible ξ) is a declared flag (`Unentailed`'s
check reads the "entailed" half). What forces the flag to exactly these two
values: among the rules correct wherever the record already determines the
claim, these are the only two that make the single error they are allowed
the same way everywhere, at any compatibility relation `E` saying which
contexts a record admits at all (total `E`, every context compatible with
every record, is the reading of the sections before this one). -/

/-- An admission rule is sound for `φ` at a compatibility relation `E`: it
    never admits a record where some compatible context makes `φ`
    false. -/
def AdmitSound (E φ : R → X → Prop) (A : R → Prop) : Prop := ∀ w ξ, E w ξ → A w → φ w ξ

/-- An admission rule is complete for `φ` at a compatibility relation `E`:
    it never rejects a record where some compatible context makes `φ`
    true. -/
def AdmitComplete (E φ : R → X → Prop) (A : R → Prop) : Prop := ∀ w ξ, E w ξ → φ w ξ → A w

/-- **Sound is "at most what the record entails" among compatible
    contexts.** -/
theorem sound_iff_le_all (E φ : R → X → Prop) (A : R → Prop) :
    AdmitSound E φ A ↔ ∀ w, A w → ∀ ξ, E w ξ → φ w ξ :=
  ⟨fun h w ha ξ he => h w ξ he ha, fun h w ξ he ha => h w ha ξ he⟩

/-- **Complete is "at least what the record has not refuted" among
    compatible contexts.** -/
theorem complete_iff_ex_le (E φ : R → X → Prop) (A : R → Prop) :
    AdmitComplete E φ A ↔ ∀ w, (∃ ξ, E w ξ ∧ φ w ξ) → A w :=
  ⟨fun h w ⟨ξ, he, hξ⟩ => h w ξ he hξ, fun h w ξ he hξ => h w ⟨ξ, he, hξ⟩⟩

/-- A false admission at a compatible context: `A` admits `w`, but some
    compatible context makes `φ` false at it. -/
def FalseAdmit (E φ : R → X → Prop) (A : R → Prop) (w : R) (ξ : X) : Prop :=
  E w ξ ∧ A w ∧ ¬ φ w ξ

/-- A false rejection at a compatible context: `A` rejects `w`, but some
    compatible context makes `φ` true at it. -/
def FalseReject (E φ : R → X → Prop) (A : R → Prop) (w : R) (ξ : X) : Prop :=
  E w ξ ∧ ¬ A w ∧ φ w ξ

/-- **An admission rule is undominated at a compatibility relation: Pareto
    non-dominance of its two error sets, read only at compatible
    contexts.** Any other rule whose false admissions and false rejections
    both fall within `A`'s has exactly `A`'s — admitting or rejecting
    anywhere else only trades one error set for the other, never shrinks
    both. Undominance names nothing about the two canonical rules
    themselves; `undominated_iff` is what ties it to them. -/
def Undominated (E φ : R → X → Prop) (A : R → Prop) : Prop :=
  ∀ B : R → Prop,
    (∀ w ξ, FalseAdmit E φ B w ξ → FalseAdmit E φ A w ξ) →
    (∀ w ξ, FalseReject E φ B w ξ → FalseReject E φ A w ξ) →
    (∀ w ξ, FalseAdmit E φ A w ξ → FalseAdmit E φ B w ξ) ∧
    (∀ w ξ, FalseReject E φ A w ξ → FalseReject E φ B w ξ)

/-- **The undominated rules at a compatibility relation are exactly the
    interval between the two canonical approximations, read over
    compatible contexts only** — "the record entails" and "the record has
    not refuted" — whenever every record is compatible with some context:
    a notion independent of either rule forces both as its only one-sided
    cases (`sound_undominated_iff`, `complete_undominated_iff`). -/
theorem undominated_iff (E φ : R → X → Prop) (hE : ∀ w, ∃ ξ, E w ξ) (A : R → Prop) :
    Undominated E φ A ↔
      (∀ w, (∀ ξ, E w ξ → φ w ξ) → A w) ∧ (∀ w, A w → ∃ ξ, E w ξ ∧ φ w ξ) := by
  constructor
  · intro hU
    refine ⟨fun w hall => ?_, fun w hA => ?_⟩
    · -- admit the entailed records too: no new false admission, only
      -- fewer false rejections.
      refine Classical.byContradiction fun hnA => ?_
      have hsub := hU (fun y => A y ∨ ∀ ξ, E y ξ → φ y ξ)
        (fun y ξ ⟨he, hB, hn⟩ => ⟨he, hB.elim id (fun h => absurd (h ξ he) hn), hn⟩)
        (fun y ξ ⟨he, hB, hp⟩ => ⟨he, fun hA' => hB (Or.inl hA'), hp⟩)
      obtain ⟨ξ, hξ⟩ := hE w
      exact (hsub.2 w ξ ⟨hξ, hnA, hall ξ hξ⟩).2.1 (Or.inr hall)
    · -- drop the refuted records: no new false rejection, only fewer
      -- false admissions.
      refine Classical.byContradiction fun hnex => ?_
      have hsub := hU (fun y => A y ∧ ∃ ξ, E y ξ ∧ φ y ξ)
        (fun y ξ ⟨he, hB, hn⟩ => ⟨he, hB.1, hn⟩)
        (fun y ξ ⟨he, hB, hp⟩ => ⟨he, fun hA' => hB ⟨hA', ξ, he, hp⟩, hp⟩)
      obtain ⟨ξ, hξ⟩ := hE w
      have hnφ : ¬ φ w ξ := fun hp => hnex ⟨ξ, hξ, hp⟩
      exact hnex (hsub.1 w ξ ⟨hξ, hA, hnφ⟩).2.1.2
  · rintro ⟨hall, hex⟩ B hFA hFR
    constructor
    · intro w ξ ⟨he, hA, hn⟩
      refine ⟨he, ?_, hn⟩
      refine Classical.byContradiction fun hnB => ?_
      obtain ⟨ξ', he', hp'⟩ := hex w hA
      exact (hFR w ξ' ⟨he', hnB, hp'⟩).2.1 hA
    · intro w ξ ⟨he, hnA, hp⟩
      refine ⟨he, fun hB => ?_, hp⟩
      have hnall : ¬ ∀ ξ, E w ξ → φ w ξ := fun h => hnA (hall w h)
      have : ∃ ξ', E w ξ' ∧ ¬ φ w ξ' :=
        Classical.byContradiction fun hno =>
          hnall fun ξ' he' => Classical.byContradiction fun hn => hno ⟨ξ', he', hn⟩
      obtain ⟨ξ', he', hn'⟩ := this
      exact hnA (hFA w ξ' ⟨he', hB, hn'⟩).2.1

/-- **Leaf exhaustion, the entailed rule.** Sound and undominated at a
    compatibility relation forces agreement with "every compatible context
    entails it" exactly, whenever every record is compatible with some
    context: soundness gives the "only if", undominance the "if". -/
theorem sound_undominated_iff (E φ : R → X → Prop) (hE : ∀ w, ∃ ξ, E w ξ) (A : R → Prop) :
    AdmitSound E φ A ∧ Undominated E φ A ↔ A = fun w => ∀ ξ, E w ξ → φ w ξ := by
  rw [sound_iff_le_all, undominated_iff E φ hE]
  constructor
  · rintro ⟨hs, hle, _⟩
    funext w; exact propext ⟨hs w, hle w⟩
  · rintro rfl
    exact ⟨fun w ha ξ he => ha ξ he, fun w h => h,
      fun w h => (hE w).elim fun ξ hξ => ⟨ξ, hξ, h ξ hξ⟩⟩

/-- **Leaf exhaustion, the unrefuted rule.** Complete and undominated at a
    compatibility relation forces agreement with "some compatible context
    has not refuted it" exactly, whenever every record is compatible with
    some context: the dual of `sound_undominated_iff`. -/
theorem complete_undominated_iff (E φ : R → X → Prop) (hE : ∀ w, ∃ ξ, E w ξ) (A : R → Prop) :
    AdmitComplete E φ A ∧ Undominated E φ A ↔ A = fun w => ∃ ξ, E w ξ ∧ φ w ξ := by
  rw [complete_iff_ex_le, undominated_iff E φ hE]
  constructor
  · rintro ⟨hc, _, hub⟩
    funext w; exact propext ⟨hub w, hc w⟩
  · rintro rfl
    exact ⟨fun w h => h, fun w h => (hE w).elim fun ξ hξ => ⟨ξ, hξ, h ξ hξ⟩, fun w h => h⟩

/-! ## Write-once, at the two modes of admission

Content about a world, read off a record that only narrows which worlds it
admits, is itself exactly the leaf-exhaustion setting above with the
content independent of the record (`entailed`, `unrefuted` are `Undominated`'s
two canonical rules at that content — `entailed_sound_undominated`,
`unrefuted_complete_undominated`). Each is admitted once, with no further
check. Write-once's unchecked clause (`writeOnce_iff`, at the oracle) says
such an admission is kept for good exactly when it is monotone. -/

section WriteOnceAdmission

variable {Z : Type} (G : Growth R) (E : R → Z → Prop) (ψ : Z → Prop)

/-- Entailed: every world the record allows satisfies `ψ`. The leaf
    exhaustion above's entailed rule, at content independent of the
    record (`entailed_sound_undominated`). -/
def entailed : R → Unit → Prop := fun w _ => ∀ z, E w z → ψ z

/-- Unrefuted: some world the record allows satisfies `ψ`. The leaf
    exhaustion above's unrefuted rule, at content independent of the
    record (`unrefuted_complete_undominated`). -/
def unrefuted : R → Unit → Prop := fun w _ => ∃ z, E w z ∧ ψ z

/-- **Entailed is the sound, undominated admission rule for `ψ`** — content
    independent of the record — among worlds compatible with `E`, whenever
    every record is compatible with some world: the leaf-exhaustion half
    backing "the two best ways to admit" at this content
    (`sound_undominated_iff`, specialized). -/
theorem entailed_sound_undominated (hZ : ∀ w, ∃ z, E w z) :
    AdmitSound E (fun _ z => ψ z) (fun w => ∀ z, E w z → ψ z) ∧
      Undominated E (fun _ z => ψ z) (fun w => ∀ z, E w z → ψ z) :=
  (sound_undominated_iff E (fun _ z => ψ z) hZ _).mpr rfl

/-- **Unrefuted is the complete, undominated admission rule for `ψ`**: the
    dual of `entailed_sound_undominated` (`complete_undominated_iff`,
    specialized). -/
theorem unrefuted_complete_undominated (hZ : ∀ w, ∃ z, E w z) :
    AdmitComplete E (fun _ z => ψ z) (fun w => ∃ z, E w z ∧ ψ z) ∧
      Undominated E (fun _ z => ψ z) (fun w => ∃ z, E w z ∧ ψ z) :=
  (complete_undominated_iff E (fun _ z => ψ z) hZ _).mpr rfl

/-- **Write-once, read at the two modes.** An admission made once, with no
    further check, is kept at every later record exactly when it is monotone
    (Write-once at the oracle). -/
theorem kept_iff (A : R → Unit → Prop) :
    Verifiable oracle () id G.grow A ↔ Monotone G A := by
  refine (writeOnce_iff (S := oracle) G () A).trans ?_
  rw [oracle_certifiable_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun _ u u' => by cases u; cases u'; rfl, h⟩⟩

/-- **The entailed admission is kept for good**, for every content, whenever
    evidence only rules worlds out. -/
theorem entailed_kept (hE : ∀ w w' z, G.grow w w' → E w' z → E w z) :
    Verifiable oracle () id G.grow (entailed E ψ) :=
  (kept_iff G _).mpr fun w w' _ h hg z hz => h z (hE w w' z hg hz)

/-- **The unrefuted admission is kept for good exactly when no growth refutes
    it.** -/
theorem unrefuted_kept_iff :
    Verifiable oracle () id G.grow (unrefuted E ψ) ↔
      ∀ w w', G.grow w w' → (∃ z, E w z ∧ ψ z) → ∃ z, E w' z ∧ ψ z := by
  rw [kept_iff]
  exact ⟨fun h w w' hg hu => h w w' () hu hg, fun h w w' _ hu hg => h w w' hg hu⟩

/-- **And evidence can refute it**: two records, the second a growth of the
    first; the first allows a world satisfying `ψ`, the second allows none.
    The non-vacuity example for `unrefuted_kept_iff`'s hypothesis. -/
theorem unrefuted_not_kept :
    ¬ Verifiable oracle () id (⟨fun a b => a = b ∨ (a = false ∧ b = true), fun _ => Or.inl rfl⟩ :
        Growth Bool).grow (unrefuted (fun w z => w = true → z = true) (fun z : Bool => z = false)) := by
  rw [unrefuted_kept_iff]
  intro h
  obtain ⟨z, hz, hψ⟩ := h false true (Or.inr ⟨rfl, rfl⟩) ⟨false, fun h => absurd h (by decide), rfl⟩
  have := hz rfl
  rw [hψ] at this
  exact absurd this (by decide)

/-- **Of the two best ways to admit what the record does not fix** —
    `entailed`, sound and undominated (`entailed_sound_undominated`), and
    `unrefuted`, complete and undominated (`unrefuted_complete_undominated`)
    — **admitting what it entails is kept for good, and admitting what it
    has not refuted is kept only until something refutes it: Write-once,
    read at the two modes of admission.** -/
theorem writeOnce_sorts_admission (hE : ∀ w w' z, G.grow w w' → E w' z → E w z) :
    Verifiable oracle () id G.grow (entailed E ψ) ∧
      (Verifiable oracle () id G.grow (unrefuted E ψ) ↔
        ∀ w w', G.grow w w' → (∃ z, E w z ∧ ψ z) → ∃ z, E w' z ∧ ψ z) :=
  ⟨entailed_kept G E ψ hE, unrefuted_kept_iff G E ψ⟩

end WriteOnceAdmission

/-- **Monotonicity's best repair from above**: "has held", ◆ (`once`). -/
theorem mono_above {G : Growth R} (φ : R → X → Prop) :
    Monotone G (image G.star φ) ∧ (∀ w ξ, φ w ξ → image G.star φ w ξ) ∧
    ∀ ψ : R → X → Prop, Monotone G ψ → (∀ w ξ, φ w ξ → ψ w ξ) →
      ∀ w ξ, image G.star φ w ξ → ψ w ξ :=
  ⟨once_monotone G φ, fun _ _ => le_once G, fun _ hψ hle => once_least G hψ hle⟩

/-- A step of growth followed by the closure is in the closure. -/
private theorem Growth.star.head {G : Growth R} {w w' w'' : R} (hg : G.grow w w')
    (hr : G.star w' w'') : G.star w w'' := by
  induction hr with
  | refl => exact .tail (.refl w) hg
  | tail _ hg' ih => exact .tail ih hg'

/-- **Monotonicity's best repair from below**: "holds from here on", along the
    closure of growth. -/
theorem mono_below {G : Growth R} (φ : R → X → Prop) :
    Monotone G (fun w ξ => ∀ w', G.star w w' → φ w' ξ) ∧
    (∀ w ξ, (∀ w', G.star w w' → φ w' ξ) → φ w ξ) ∧
    ∀ ψ : R → X → Prop, Monotone G ψ → (∀ w ξ, ψ w ξ → φ w ξ) →
      ∀ w ξ, ψ w ξ → ∀ w', G.star w w' → φ w' ξ :=
  ⟨fun _ _ _ h hg w'' hr => h w'' (Growth.star.head hg hr),
   fun w _ h => h w (.refl w),
   fun _ hψ hle w ξ h w' hr => hle w' ξ (mono_closure hψ w w' ξ h hr)⟩

/-! ## The as-of restriction -/

/-- The as-of restriction of `φ` along a growth `G`: true at `w` once `G` has
    grown the anchor `w_t` into `w` and `φ` held at the anchor. -/
def asOfAlong (G : Growth R) (w_t : R) (φ : R → X → Prop) : R → X → Prop :=
  fun w ξ => G.grow w_t w ∧ φ w_t ξ

/-- The as-of restriction is monotone for every claim, by transitivity of the
    growth alone. -/
theorem asOfAlong_monotone {G : Growth R} (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c)
    (w_t : R) (φ : R → X → Prop) : Monotone G (asOfAlong G w_t φ) :=
  fun _ _ _ ⟨hg, hφ⟩ hg' => ⟨htrans _ _ _ hg hg', hφ⟩

/-- The as-of restriction of a determined claim is determined. -/
theorem asOfAlong_determined (G : Growth R) {φ : R → X → Prop} (hd : Determined φ) (w_t : R) :
    Determined (asOfAlong G w_t φ) :=
  fun _ ξ ξ' => and_congr Iff.rfl (hd w_t ξ ξ')

/-- At the anchor, the as-of restriction is the claim itself, by reflexivity. -/
theorem asOfAlong_at_anchor (G : Growth R) (w_t : R) (φ : R → X → Prop) (ξ : X) :
    asOfAlong G w_t φ w_t ξ ↔ φ w_t ξ :=
  ⟨And.right, fun h => ⟨G.refl w_t, h⟩⟩

/-- **The as-of restriction is least**: a monotone claim that agrees with `φ`
    at the anchor holds wherever the as-of restriction does. -/
theorem asOfAlong_least {G : Growth R} {w_t : R} {φ ψ : R → X → Prop} (hψ : Monotone G ψ)
    (h : ∀ ξ, φ w_t ξ → ψ w_t ξ) : ∀ w ξ, asOfAlong G w_t φ w ξ → ψ w ξ :=
  fun w ξ ⟨hg, hφ⟩ => hψ w_t w ξ (h ξ hφ) hg

/-- **The as-of repair, over a transitive growth.** Every determined claim
    pinned to an anchor has an enduring scheme at the oracle stratum, over any
    commitment to the growth. Refutation's as-of half is the closure form,
    which needs no transitivity (`asOfStar_verifiable`). -/
theorem asOfAlong_verifiable {G : Growth R} (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c)
    {Comm : Type} (Γ : Commitment G Comm) {φ : R → X → Prop} (hd : Determined φ) (w_t : R) :
    Verifiable oracle () Γ.C G.grow (asOfAlong G w_t φ) :=
  (non_crossing_hidden_oracle_G Γ.C Γ.cohesive _).mpr
    ⟨asOfAlong_determined G hd w_t, asOfAlong_monotone htrans w_t φ⟩

/-- The as-of restriction along the closure of growth: true at `w` once the
    anchor has grown into `w` by any number of steps, and `φ` held at the
    anchor. -/
def asOfStar (G : Growth R) (w_t : R) (φ : R → X → Prop) : R → X → Prop :=
  fun w ξ => G.star w_t w ∧ φ w_t ξ

/-- At the anchor, the as-of restriction along the closure is the claim
    itself. -/
theorem asOfStar_at_anchor (G : Growth R) (w_t : R) (φ : R → X → Prop) (ξ : X) :
    asOfStar G w_t φ w_t ξ ↔ φ w_t ξ :=
  ⟨And.right, fun h => ⟨.refl w_t, h⟩⟩

/-- **The as-of restriction along the closure is least**, over every growth:
    a monotone claim that agrees with `φ` at the anchor holds wherever the
    as-of restriction does, since it is monotone along the closure
    (`mono_closure`). -/
theorem asOfStar_least {G : Growth R} {w_t : R} {φ ψ : R → X → Prop} (hψ : Monotone G ψ)
    (h : ∀ ξ, φ w_t ξ → ψ w_t ξ) : ∀ w ξ, asOfStar G w_t φ w ξ → ψ w ξ :=
  fun w ξ ⟨hr, hφ⟩ => mono_closure hψ w_t w ξ (h ξ hφ) hr

/-- **Every monotone claim is the union of its as-of restrictions** along
    the closure, by reflexivity and monotonicity along the closure. -/
theorem monotone_basis {G : Growth R} {φ : R → X → Prop} (h : Monotone G φ) (w : R) (ξ : X) :
    φ w ξ ↔ ∃ w_t, asOfStar G w_t φ w ξ :=
  ⟨fun hφ => ⟨w, .refl w, hφ⟩, fun ⟨w_t, hr, hφ⟩ => mono_closure h w_t w ξ hφ hr⟩

/-! ## Uniform pins -/

/-- A pin fixes one coordinate of a claim to a value `a`, giving the claim
    `pin a`. **It is uniform for a class `P`** when the claim read jointly over
    the record and the pinned coordinate, `(w, a) ↦ pin a w`, is in `P`. -/
def UniformPin {A Y : Type} (P : (R × A → Y → Prop) → Prop) (pin : A → R → Y → Prop) : Prop :=
  P (fun p y => pin p.2 p.1 y)

/-- **The witness's pin is uniform.** Pinning the context gives, read over the
    record and the context together, the recorded claim, which is
    determined. -/
theorem uniformPin_witness (φ : R → X → Prop) :
    UniformPin Determined (fun (ξ : X) (w : R) (_ : Unit) => φ w ξ) :=
  recorded_determined φ

/-- **The watcher's pin is uniform**: the as-of claim along the closure, read
    over the record and the anchor, with the record growing and the anchor
    fixed, is monotone for every claim, over every growth. Refutation's as-of
    half (`asOfStar_verifiable`) rests on it. -/
theorem asOf_joint_monotone (G : Growth R) (φ : R → X → Prop) :
    UniformPin (Monotone (withCtx G)) (fun (w_t : R) => asOfStar G w_t φ) := by
  rintro ⟨w, a⟩ ⟨w', a'⟩ ξ ⟨hr, h⟩ ⟨hg, he⟩
  cases he
  exact ⟨hr.tail hg, h⟩

/-- **The as-of repair on any growth**, transitive or not, erasing or not:
    every determined claim pinned to an anchor along the closure has an
    enduring scheme at the oracle stratum, over any commitment function
    cohesive along the growth (a commitment is one, `Commitment.cohesive`).
    This is Refutation's as-of half. -/
theorem asOfStar_verifiable {G : Growth R} {Comm : Type} (κ : R → Comm)
    (hcoh : Cohesive G κ) (w_t : R) {φ : R → X → Prop} (hd : Determined φ) :
    Verifiable oracle () κ G.grow (asOfStar G w_t φ) :=
  (non_crossing_hidden_oracle_G κ hcoh _).mpr
    ⟨fun _ ξ ξ' => and_congr Iff.rfl (hd w_t ξ ξ'),
      fun w w' ξ h hg => asOf_joint_monotone G φ (w, w_t) (w', w_t) ξ h ⟨hg, rfl⟩⟩

/-! ## The normal form -/

/-- The image of a certifiable set of anchors along a relation whose graph is
    certifiable is certifiable: the certificate is the anchor, its
    certificate, and the relation's. -/
theorem image_certifiable (hS : S.Closed) {eR : S.Enc R} {ρ : R → R → Prop}
    (hρ : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => ρ p.1 p.2))
    {A : R → X → Prop} (hA : Certifiable S eR A) : Certifiable S eR (image ρ A) := by
  obtain ⟨W, eW, Chk, hChk, hiff⟩ := hA
  obtain ⟨V, eV, ChkR, hChkR, hiffR⟩ := hρ
  refine ⟨R × W × V, S.prod eR (S.prod eW eV),
    fun w c => Chk c.1 c.2.1 ∧ ChkR (c.1, w) c.2.2, ?_, fun w ξ => ?_⟩
  · exact hS.dec_and
      (hS.dec_comp (f := fun p : R × (R × W × V) => (p.2.1, p.2.2.1)) hChk
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
          (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd))))
      (hS.dec_comp (f := fun p : R × (R × W × V) => ((p.2.1, p.1), p.2.2.2)) hChkR
        (hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd) hS.fn_fst)
          (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd))))
  · constructor
    · rintro ⟨w₀, hr, ha⟩
      obtain ⟨t, ht⟩ := (hiff w₀ ξ).1 ha
      obtain ⟨t', ht'⟩ := (hiffR (w₀, w) ()).1 hr
      exact ⟨(w₀, t, t'), ht, ht'⟩
    · rintro ⟨⟨w₀, t, t'⟩, ht, ht'⟩
      exact ⟨w₀, (hiffR (w₀, w) ()).2 ⟨t', ht'⟩, (hiff w₀ ξ).2 ⟨t, ht⟩⟩

/-- **A claim is certifiable and monotone exactly when it is ◆ of a
    certifiable claim.** At a closed stratum where the closure of growth has
    a certifiable graph, no transitivity of the growth assumed. Forward, a
    monotone claim is ◆ of itself (`once_of_monotone`); back, ◆ of a
    certifiable claim is certifiable (`image_certifiable`) and monotone. -/
theorem cert_mono_eq_once (hS : S.Closed) {G : Growth R} {eR : S.Enc R}
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => G.star p.1 p.2))
    (φ : R → X → Prop) :
    (Certifiable S eR φ ∧ Monotone G φ) ↔
      ∃ A : R → X → Prop, Certifiable S eR A ∧ φ = once G A := by
  constructor
  · rintro ⟨hc, hm⟩
    exact ⟨φ, hc, (once_of_monotone G hm).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨image_certifiable hS hG hA, once_monotone G A⟩

/-! ## Refutation's fact half -/

section Refutation

variable {Entry Context : Type}

/-- **Refutation's fact half, over any growth that erases nothing.** That an
    entry is recorded and refuted has an enduring scheme at the oracle
    stratum, over any commitment function cohesive along the growth (a
    commitment is one, `Commitment.cohesive`): the claim reads only which
    entries are present, so it is determined and, positive in presence,
    monotone wherever growth erases nothing (`positive_presence_monotone`);
    the oracle line along growth (`non_crossing_hidden_oracle_G`) then
    gives the verifier. Once recorded, the testimony and its refutation stay
    recorded. `refutes` is whatever the domain counts as refuting `v`. -/
theorem refuted_verifiable {G : Growth (Record Entry)} (hG : ErasesNothing G)
    {Comm : Type} (κ : Record Entry → Comm) (hcoh : Cohesive G κ) (v : Entry)
    (refutes : Entry → Prop) :
    Verifiable oracle () κ G.grow
      (fun w (_ : Context) => v ∈ w ∧ ∃ e ∈ w, refutes e) :=
  (non_crossing_hidden_oracle_G κ hcoh _).mpr
    ⟨fun _ _ _ => Iff.rfl,
     positive_presence_monotone hG fun _ _ _ hi ⟨hv, e, he, hr⟩ =>
       ⟨hi v hv, e, hi e he, hr⟩⟩

end Refutation

end Factoring
