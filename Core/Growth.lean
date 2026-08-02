import Core.Schemes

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

/-- **`Core.Endurance`'s biconditional over an arbitrary growth relation.**

The commitment is taken apart into the two obligations that face the order — `VC`'s
soundness and completeness — rather than bundled, so the hypothesis list is exactly
what the proof consumes and nothing else. `binding` does not appear: the enduring leg
never uses it.

`hrefl` is the *only* property of `grow` required. -/
theorem endurance_iff_monotone_over
    (grow : Record → Record → Prop) (hrefl : ∀ w, grow w w)
    {Comm : Type} (C : Record → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → grow w₀ w)
    (vc_complete : ∀ w₀ w, grow w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim) (hd : Determined φ) (hnp : NPMembership (determinedProj φ hd)) :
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
    refine ⟨Record × Witness × VCProof,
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
    {Comm : Type} (Γ : Commitment Comm) (φ : Claim)
    (hd : Determined φ) (hnp : NPMembership (determinedProj φ hd)) :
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
def Incl (w w' : Record) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record) : Incl w w := fun _ he => he

/-- Inclusion is strictly weaker than prefix: `[e]` includes into `[e, e]` and back,
    so inclusion is not antisymmetric, while prefix is (`ext_antisymm`). The two
    orders are therefore genuinely different, not a renaming. -/
theorem incl_not_antisymm (e : Entry) :
    ∃ w w' : Record, Incl w w' ∧ Incl w' w ∧ w ≠ w' := by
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
    ∃ (VCProof : Type) (VC : Record → Record → VCProof → Prop),
      (∀ w₀ w h₀ h π, VC h₀ h π → h₀ = id w₀ → h = id w → Incl w₀ w) ∧
      (∀ w₀ w, Incl w₀ w → ∃ π, VC (id w₀) (id w) π) :=
  ⟨Unit, fun h₀ h _ => Incl h₀ h,
    fun _ _ _ _ _ hvc h₀eq heq => by
      simp only [id] at h₀eq heq; rw [h₀eq, heq] at hvc; exact hvc,
    fun _ _ hincl => ⟨(), hincl⟩⟩

/-- The biconditional over inclusion. Nothing in the proof noticed the change of
    order. Inhabited by `incl_obligations_satisfiable`. -/
theorem endurance_iff_monotone_incl
    {Comm : Type} (C : Record → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → Incl w₀ w)
    (vc_complete : ∀ w₀ w, Incl w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim) (hd : Determined φ) (hnp : NPMembership (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, Incl w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → Incl w w' → φ w' ξ) :=
  endurance_iff_monotone_over Incl incl_refl C VCProof VC vc_sound vc_complete φ hd hnp

end EonEalm
