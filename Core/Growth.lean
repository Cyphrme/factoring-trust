import Core.Schemes
import Core.CollisionExtraction
import Core.Endurance

/-!
# Growth — the endurance biconditional needs only reflexivity

`Core.Model` fixes `⊑` as list-prefix, and the paper's prose leans on records being
**append-only** in six places. This module shows that premise is doing no work in the
central result: `endurance_iff_monotone_over` is `Core.Endurance`'s biconditional
restated over an *arbitrary* relation `grow` on records, and the only property of
`grow` it consumes is **reflexivity**.

Why transitivity is not needed is visible in `Core.Endurance`'s own proof rather than
hidden: `enduringScheme_enduringSound` reaches `w'` from the certificate's anchor
`c.1` by applying `Monotone` **twice** — once along `c.1 ⊑ w`, once along `w ⊑ w'` —
never composing the two order steps. The monotonicity hypothesis absorbs exactly what
transitivity would otherwise have supplied. Antisymmetry is never reached for at all.

This is stated additively, not by refactoring `Core.Model`. Full parameterization of
the *carrier* would be false advertising: `Effective.Trichotomy` unfolds `⊑` into
`w ++ w'.drop w.length`, and `Witness.Cells` / `Effective.NonCertifiable` quantify
over `e ∈ w`. Those genuinely need `Record = List Entry`. What is generic is the
**order**, and that is what is claimed here and nowhere more.

Two instantiations follow the theorem: list-prefix, recovering the concrete
development, and **element-inclusion**, which is a reflexive order that is not a
prefix order and is the order CALM's monotonicity actually lives over.
-/

namespace EonEalm

variable {Entry Context : Type} [Nonempty Context]

/-- **`Core.Endurance`'s biconditional over an arbitrary growth relation.**

The commitment is taken apart into the two obligations that face the order — `VC`'s
soundness and completeness — rather than bundled, so the hypothesis list is exactly
what the proof consumes and nothing else. `binding` does not appear: the enduring leg
never uses it.

`hrefl` is the *only* property of `grow` required. -/
theorem endurance_iff_monotone_over
    (grow : Record Entry → Record Entry → Prop) (hrefl : ∀ w, grow w w)
    {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → grow w₀ w)
    (vc_complete : ∀ w₀ w, grow w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, grow w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → grow w w' → φ w' ξ) := by
  obtain ⟨Witness, Chk, hchk⟩ := hnp
  constructor
  · -- ⟹ : completeness supplies a certificate at `w`; enduring soundness on it
    -- lifts `φ` to every `w' ⊒ w` at the same `ξ`, which is monotonicity verbatim.
    rintro ⟨Proof, V, hcomplete, hsound⟩ w w' ξ hφ hww'
    obtain ⟨c, hc⟩ := hcomplete w ξ hφ
    exact hsound w c hc w' ξ hww'
  · -- ⟸ : the construction. Certificate `(w, t, π)` with `π` the *reflexive*
    -- completeness proof — the single use of `hrefl` in the development.
    intro hm
    refine ⟨Record Entry × Witness × VCProof,
      fun h c => Chk c.1 c.2.1 ∧ VC (C c.1) h c.2.2, ?_, ?_⟩
    · intro w ξ hφ
      obtain ⟨t, ht⟩ := (hchk w).mp ((determinedProj_iff hd w ξ).mpr hφ)
      obtain ⟨π, hπ⟩ := vc_complete w w (hrefl w)
      exact ⟨(w, t, π), ht, hπ⟩
    · rintro w c ⟨hcy, hvc⟩ w' ξ hww'
      have hgrow : grow c.1 w := vc_sound c.1 w (C c.1) (C w) c.2.2 hvc rfl rfl
      have hφc : φ c.1 ξ :=
        (determinedProj_iff hd c.1 ξ).mp ((hchk c.1).mpr ⟨c.2.1, hcy⟩)
      -- `Monotone` applied twice, never `grow` composed: this is why the order
      -- needs no transitivity.
      exact hm w w' ξ (hm c.1 w ξ hφc hgrow) hww'

/-! ## Instance 1 — list-prefix, recovering the concrete development -/

/-- The concrete order is one instance: `⊑` with `ext_refl`. Read against
    `Core.Endurance.endurance_iff_monotone`, this is the same statement with the
    `Commitment` bundle opened up. -/
theorem endurance_iff_monotone_prefix
    {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (Γ.C w) c) ∧
        (∀ w c, V (Γ.C w) c → ∀ w' ξ, w ⊑ w' → φ w' ξ))
      ↔ Monotone φ :=
  endurance_iff_monotone_over Ext ext_refl Γ.C Γ.VCProof Γ.VC
    Γ.soundness Γ.completeness φ hd hnp

/-! ## Instance 2 — element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and `Core.Model`'s
`ext_antisymm` has no analogue. The biconditional holds over it regardless, which is
the genericity claim made concrete. -/

/-- Element inclusion: every entry of `w` occurs in `w'`. -/
def Incl (w w' : Record Entry) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record Entry) : Incl w w := fun _ he => he

/-- Inclusion is strictly weaker than prefix: `[e]` includes into `[e, e]` and back,
    so inclusion is not antisymmetric, while prefix is (`ext_antisymm`). The two
    orders are therefore genuinely different, not a renaming. -/
theorem incl_not_antisymm (e : Entry) :
    ∃ w w' : Record Entry, Incl w w' ∧ Incl w' w ∧ w ≠ w' := by
  refine ⟨[e], [e, e], ?_, ?_, ?_⟩
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · simp

/-- Non-vacuity witness for the inclusion instance, mirroring
    `Core.Commitment.idCommitment`'s role: `Comm := Record`, `C := id`, `VC` the
    inclusion relation itself. Without this the theorem below is conditional on a
    hypothesis set nothing is known to satisfy, and `Core.Commitment`'s own
    doc-comment is explicit that an unwitnessed structure is not a result. -/
theorem incl_obligations_satisfiable :
    ∃ (VCProof : Type) (VC : Record Entry → Record Entry → VCProof → Prop),
      (∀ w₀ w h₀ h π, VC h₀ h π → h₀ = id w₀ → h = id w → Incl w₀ w) ∧
      (∀ w₀ w, Incl w₀ w → ∃ π, VC (id w₀) (id w) π) :=
  ⟨Unit, fun h₀ h _ => Incl h₀ h,
    fun _ _ _ _ _ hvc h₀eq heq => by
      simp only [id] at h₀eq heq; rw [h₀eq, heq] at hvc; exact hvc,
    fun _ _ hincl => ⟨(), hincl⟩⟩

/-- The biconditional over inclusion. Nothing in the proof noticed the change of
    order. Inhabited by `incl_obligations_satisfiable`. -/
theorem endurance_iff_monotone_incl
    {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → Incl w₀ w)
    (vc_complete : ∀ w₀ w, Incl w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, Incl w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → Incl w w' → φ w' ξ) :=
  endurance_iff_monotone_over Incl incl_refl C VCProof VC vc_sound vc_complete φ hd hnp

/-! ## An existential entry-claim, monotone over `Ext`

The paper's Refutation law (`docs/paper/_03-grammar.qmd`) reads "some entry
refutes `c`" as a monotone claim; this is the theorem behind it. `Ext`/`⊑`
only ever appends
(`Core.Model.Ext`), so any entry a record already carries survives every
extension — the general fact below,
stated for an arbitrary entry predicate `p` since this file carries no refutation
vocabulary of its own to specialize against; the calculus instantiates `p` to
its own refutation predicate on entries. -/

omit [Nonempty Context] in
/-- **`existsEntry_monotone`**: for any entry predicate `p`, "some entry of the
    record satisfies `p`" is `Monotone` — the same two-line append argument
    `Effective.NonCertifiable.stuckClaim_monotone` and
    `Witness.Cells.inclusionClaim_monotone` each use for their own fixed predicate,
    generalized to an arbitrary one. Serves the paper's Refutation law
    (`docs/paper/_03-grammar.qmd`), "some entry refutes `c`" is monotone:
    that claim is the case `p := refutes · c`. -/
theorem existsEntry_monotone (p : Entry → Prop) :
    Monotone (fun w (_ : Context) => ∃ e ∈ w, p e) := by
  rintro w w' _ ⟨e, hmem, hp⟩ ⟨u, rfl⟩
  exact ⟨e, List.mem_append_left u hmem, hp⟩

/-! ## The snapshot leg — order-free by construction, not by generalization

The endurance leg needed a theorem (`endurance_iff_monotone_over`) because `Monotone`
and `EnduringSound` both mention `⊑`. The snapshot leg needs none:
`Core.Snapshot.snapshot_characterization` consumes only `Γ.C` and `Γ.binding` and never
reaches `Γ.VC`, `Γ.soundness`, or `Γ.completeness` — the three order-facing fields. The
statement below makes that visible by taking the commitment function and its
binding hypothesis directly, with **no growth relation anywhere in the signature**.

So the two legs are generic for different reasons, and saying so is more honest than
claiming a uniform generalization: endurance is generic *because monotonicity absorbs
what transitivity would supply*; snapshot is generic *because the order never enters*. -/

/-- **The snapshot characterization with no order in sight.** `φ` admits a
    snapshot-sound scheme over a binding commitment function iff `φ` is record-determined
    and `φ̂` is certifiable. Mirrors `Core.Snapshot.snapshot_characterization` with the
    `Commitment` bundle opened, and the opening is the point: the surviving hypotheses
    are `C` and injectivity, nothing else. -/
theorem snapshot_characterization_orderfree {Comm : Type}
    (C : Record Entry → Comm) (hbind : ∀ w w', C w = C w' → w = w') (φ : Claim Entry Context) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ ξ, φ w ξ))
      ↔ ∃ hd : Determined φ, HasChecker (determinedProj φ hd) := by
  constructor
  · rintro ⟨Proof, V, hcomplete, hsound⟩
    have hd : Determined φ := by
      intro w ξ ξ'
      constructor
      · intro h
        obtain ⟨c, hc⟩ := hcomplete w ξ h
        exact hsound w c hc ξ'
      · intro h
        obtain ⟨c, hc⟩ := hcomplete w ξ' h
        exact hsound w c hc ξ
    refine ⟨hd, Proof, fun w t => V (C w) t, fun w => ⟨?_, ?_⟩⟩
    · intro hφproj
      exact hcomplete w (Classical.ofNonempty) ((determinedProj_iff hd w (Classical.ofNonempty)).mp hφproj)
    · rintro ⟨t, ht⟩
      exact (determinedProj_iff hd w (Classical.ofNonempty)).mpr (hsound w t ht (Classical.ofNonempty))
  · rintro ⟨hd, Witness, Chk, hchk⟩
    refine ⟨Record Entry × Witness, fun h c => C c.1 = h ∧ Chk c.1 c.2, ?_, ?_⟩
    · intro w ξ hφ
      obtain ⟨t, ht⟩ := (hchk w).mp ((determinedProj_iff hd w ξ).mpr hφ)
      exact ⟨(w, t), rfl, ht⟩
    · intro w c hacc ξ
      exact (determinedProj_iff hd w ξ).mp
        (collision_extraction_reduction_of_noCollision C Witness Chk
          (determinedProj φ hd) hchk hbind w c hacc)

/-! ## The restriction cure

`endurance_iff_monotone_over` above shows *reflexivity* alone builds an enduring
scheme once `φ` is already `Monotone`. The complementary fact: fixing a claim to a
single vantage point `w_t` (its "as-of-`t` restriction") is `Monotone` for **every**
`φ`, and the property doing that work is *transitivity* of `⊑` — reflexivity never
appears in the proof below. Stating both side by side is the paper's asymmetry
claim made mechanical, not merely asserted: `endurance_iff_monotone_over` consumes
`hrefl` and nothing else; `asOf_monotone` consumes `ext_trans` and nothing else. -/

/-- The as-of-`t` restriction of `φ`: true at `w` once the anchor record `w_t` has
    already been reached (`w_t ⊑ w`) and `φ` held there. -/
def asOf (w_t : Record Entry) (φ : Claim Entry Context) : Claim Entry Context := fun w ξ => w_t ⊑ w ∧ φ w_t ξ

omit [Nonempty Context] in
/-- **The restriction cure.** `asOf w_t φ` is `Monotone` for every `φ`, by
    transitivity of `⊑` alone: extending past `w` extends past `w_t` too. -/
theorem asOf_monotone (w_t : Record Entry) (φ : Claim Entry Context) : Monotone (asOf w_t φ) :=
  fun _w _w' _ξ ⟨hwt, hφ⟩ hww' => ⟨ext_trans hwt hww', hφ⟩

omit [Nonempty Context] in
/-- **The restriction's missing half.** `asOf_monotone` shows the restricted
    claim is cheap in the sense that monotone claims are cheap in general
    (`fun _ _ => True` is monotone too); this closes the vacuity objection
    `hasChecker_trivial` exists to pre-empt, by tying the restriction back
    to `φ` itself: at the anchor `w_t` exactly, `asOf w_t φ` is *equivalent*
    to `φ`, not merely implied by it. `ext_refl` supplies the forward
    direction (reflexivity, the complement to `asOf_monotone`'s transitivity),
    and the backward direction is definitional. -/
theorem asOf_at_anchor (w_t : Record Entry) (φ : Claim Entry Context) (ξ : Context) :
    asOf w_t φ w_t ξ ↔ φ w_t ξ :=
  ⟨fun h => h.2, fun h => ⟨ext_refl w_t, h⟩⟩

omit [Nonempty Context] in
/-- `asOf w_t φ` inherits `Determined` from `φ`: the first conjunct never
    mentions `ξ`, and the second is `hd` applied at the single fixed point `w_t`. -/
theorem asOf_determined {φ : Claim Entry Context} (hd : Determined φ) (w_t : Record Entry) :
    Determined (asOf w_t φ) := by
  intro w ξ ξ'
  constructor
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mp hφ⟩
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mpr hφ⟩

/-- `asOf w_t φ` inherits `HasChecker` from `φ`'s: the same witness/checker
    pair for `φ`'s determined projection at the single point `w_t`, guarded by
    `w_t ⊑ w`. -/
theorem asOf_hasChecker {φ : Claim Entry Context} (hd : Determined φ)
    (hnp : HasChecker (determinedProj φ hd)) (w_t : Record Entry) :
    HasChecker (determinedProj (asOf w_t φ) (asOf_determined hd w_t)) := by
  obtain ⟨Witness, Chk, hchk⟩ := hnp
  refine ⟨Witness, fun w t => w_t ⊑ w ∧ Chk w_t t, fun w => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨hext, hφ⟩ := (determinedProj_iff (asOf_determined hd w_t) w (Classical.ofNonempty)).mp h
    obtain ⟨t, ht⟩ := (hchk w_t).mp ((determinedProj_iff hd w_t (Classical.ofNonempty)).mpr hφ)
    exact ⟨t, hext, ht⟩
  · rintro ⟨t, hext, ht⟩
    refine (determinedProj_iff (asOf_determined hd w_t) w (Classical.ofNonempty)).mpr ⟨hext, ?_⟩
    exact (determinedProj_iff hd w_t (Classical.ofNonempty)).mp ((hchk w_t).mpr ⟨t, ht⟩)

/-- **Every determined, certifiable claim has a monotone as-of-`t` restriction,
    hence an enduring scheme** — the restriction cure composed with
    `endurance_construction`: pin `φ` to a fixed vantage point, get
    monotonicity for free by transitivity, and the enduring scheme follows with
    no further hypothesis on `φ` itself (in particular `φ` need not be
    `Monotone`). -/
theorem asOf_enduring {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : Determined φ) (hnp : HasChecker (determinedProj φ hd)) (w_t : Record Entry) :
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  endurance_construction Γ (asOf w_t φ) (asOf_determined hd w_t)
    (asOf_monotone w_t φ) (asOf_hasChecker hd hnp w_t)

end EonEalm
