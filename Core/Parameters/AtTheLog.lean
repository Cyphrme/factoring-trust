import Core.Parameters.Erasure
import Core.Verification.AtTheLog

/-!
# Part 2, at the log

The log's growth is antisymmetric (`ext_antisymm`), so every commitment to it
binds (`prefix_commitment_binds`), and the first grant, cohesion, is binding
there, as is carrying an exact extension check
(`prefix_cohesive_iff_binding`): the commitment is the record itself, and a
commitment function receives every record injectively
(`commitment_codomain_embeds_record`). A digest space smaller than the records
admits no commitment at all, and no construction can supply one: at the
smallest, `Bool`, three records collide (`no_injection_record_to_bool`). The
obstruction is soundness itself, not a missing construction: a verifier
complete and sound for a claim that separates two colliding records cannot
exist (`no_soundness_at_a_collision`).

This is why the polynomial stratum differs in kind from the ones above it: a
succinct commitment must give up uniform, information-theoretic soundness.
Stating that quantitatively needs a size measure on entries, which this
package does not have; the `Bool` endpoint fixes the shape.
-/

namespace Factoring

variable {Entry : Type}

/-- **Extension proofs bind at the log.** A commitment whose extension proofs
    are sound and complete for the log's growth is injective: records it
    identifies grow into each other (`Commitment.ker'`), and the prefix order is
    antisymmetric (`ext_antisymm`). So a deployed commitment at the log
    already carries the injectivity the snapshot leg asks for. -/
theorem prefix_commitment_binds {Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) :
    ∀ w w', Γ.C w = Γ.C w' → w = w' :=
  fun w w' h => let ⟨h₁, h₂⟩ := Γ.ker' w w' h; ext_antisymm h₁ h₂

/-- **At the log the grant is binding, and an exact extension check exists
    exactly then.** A commitment function is cohesive along the log's growth
    exactly when it is injective: records it identifies are joined by the
    closure of the prefix order, which is the prefix order itself, both
    ways, and the prefix order is antisymmetric (`ext_antisymm`). And it is
    injective exactly when it carries an extension check exact for the
    log's growth: neighbourhood-equivalent records are equal at the log, so
    an injective function identifies only those (`commitment_iff_ker_nbhd`),
    and conversely a commitment binds (`prefix_commitment_binds`). So at the
    log the abstract grant, the deployed object and binding coincide, and a
    collision is exactly a failure of cohesion. -/
theorem prefix_cohesive_iff_binding {Comm : Type} (κ : Record Entry → Comm) :
    (Cohesive (prefixGrowth Entry) κ ↔ Binding κ) ∧
      (Binding κ ↔ ∃ Γ : Commitment (prefixGrowth Entry) Comm, Γ.C = κ) := by
  have hext : ∀ {w w' : Record Entry},
      (prefixGrowth Entry).star w w' → w ⊑ w' := by
    intro w w' h
    induction h with
    | refl => exact ext_refl _
    | tail _ hg ih => exact ext_trans ih hg
  refine ⟨⟨fun h w w' e =>
      ext_antisymm (hext (h w w' e)) (hext (h w' w e.symm)),
    cohesive_of_binding _⟩, ⟨fun hb => ?_, ?_⟩⟩
  · refine (commitment_iff_ker_nbhd _ κ).mpr fun w w' e => ?_
    obtain rfl := hb w w' e
    exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · rintro ⟨Γ, rfl⟩
    exact prefix_commitment_binds Γ

/-! ## Incompressibility — binding's price, mechanized

Binding with compression is unsatisfiable at the log, and that is a theorem.
`prefix_commitment_binds` says `C` is injective, so every
`Commitment Comm` exhibits an injection `Record ↪ Comm`: the codomain is at least
as large as the entire record space. A digest space — a codomain *smaller* than
`Record` — therefore admits no `Commitment` at all, and no construction can supply
one; nor does it admit a cohesive commitment function, since at the log cohesion
is binding (`prefix_cohesive_iff_binding`). `Bool` is the smallest digest space
and settles the general shape: one entry already makes the record space larger
than any two-element codomain. -/

/-- Incompressibility, abstract form: a `Commitment` codomain receives all of
    `Record` injectively. Compression is not merely unassumed — it is excluded. -/
theorem commitment_codomain_embeds_record {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) :
    ∃ f : Record Entry → Comm, ∀ w w', f w = f w' → w = w' :=
  ⟨Γ.C, prefix_commitment_binds Γ⟩

/-- Pigeonhole at the smallest digest space: given one entry, `[]`, `[e]`, `[e, e]`
    are three distinct records and `Bool` has two values, so two must collide. -/
theorem no_injection_record_to_bool (e : Entry) (f : Record Entry → Bool)
    (hinj : ∀ w w', f w = f w' → w = w') : False := by
  have key : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases key (f []) (f [e]) (f [e, e]) with h | h | h
  · exact absurd (hinj _ _ h) (by simp)
  · exact absurd (hinj _ _ h) (by simp)
  · exact absurd (hinj _ _ h) (by simp)

/-- No verifier is both complete and sound at a collision. If `Cw w₁ = Cw w₂` while
    `ψ` separates `w₁` from `w₂`, then the certificate completeness supplies at `w₁`
    is accepted at `w₂` — the verifier cannot tell them apart, it sees only the
    commitment — and soundness turns that acceptance into `ψ w₂`. The GENERAL
    direction: an arbitrary verifier `V` *assumed* complete and sound, contradicted
    by any collision that separates a claim, no injectivity hypothesis anywhere. -/
theorem no_soundness_at_a_collision {Comm Proof : Type}
    (Cw : Record Entry → Comm) (V : Comm → Proof → Prop) (ψ : Record Entry → Prop)
    (hcomplete : ∀ w, ψ w → ∃ c, V (Cw w) c)
    (hsound : ∀ w c, V (Cw w) c → ψ w)
    {w₁ w₂ : Record Entry} (hcol : Cw w₁ = Cw w₂)
    (h₁ : ψ w₁) (h₂ : ¬ ψ w₂) : False := by
  obtain ⟨c, hc⟩ := hcomplete w₁ h₁
  exact h₂ (hsound w₂ c (hcol ▸ hc))

/-- Appending erases nothing: the log's growth keeps every entry, so a log is a
    monimograph. -/
theorem prefix_erases_nothing {Entry : Type} : ErasesNothing (prefixGrowth Entry) :=
  fun _ _ ⟨u, h⟩ _ he => h ▸ List.mem_append_left u he

end Factoring
