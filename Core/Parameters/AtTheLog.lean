import Core.Parameters.Erasure
import Core.Verification.AtTheLog

/-!
# Part 2, at the log

The log's growth is antisymmetric (`ext_antisymm`), so every commitment to it
binds (`prefix_commitment_binds`): the commitment is the record itself, and a
commitment function receives every record injectively
(`commitment_codomain_embeds_record`). A digest space smaller than the records
admits no commitment at all, and no construction can supply one: at the
smallest, `Bool`, three records collide (`no_injection_record_to_bool`), and no
uniformly sound offline verification exists over a one-bit digest
(`no_uniform_soundness_over_bool`), nor over any finite one
(`no_uniform_soundness_finite`). The obstruction is soundness itself, not a
missing construction: a verifier complete and sound for a claim that separates
two colliding records cannot exist (`no_soundness_at_a_collision`).

This is why the polynomial stratum differs in kind from the ones above it: a
succinct commitment must give up uniform, information-theoretic soundness.
Stating that quantitatively needs a size measure on entries, which this
package does not have; the `Bool` endpoint fixes the shape. An expanding
commitment, one whose function is not the identity, is the collision-free
commitment at `Option.some` (`optionCommitment`).
-/

namespace Factoring

variable {Entry : Type}

/-- **Extension proofs bind at the log.** A commitment whose extension proofs
    are sound and complete for the log's growth is injective: records it
    identifies grow into each other (`Commitment.ker'`), and the prefix order is
    antisymmetric (`ext_antisymm`). So the commitment the characterization takes
    at the log already carries the injectivity the snapshot leg asks for. -/
theorem prefix_commitment_binds {Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) :
    ∀ w w', Γ.C w = Γ.C w' → w = w' :=
  fun w w' h => let ⟨h₁, h₂⟩ := Γ.ker' w w' h; ext_antisymm h₁ h₂

/-! ## Incompressibility — binding's price, mechanized

Binding with compression is unsatisfiable at the log, and that is a theorem.
`prefix_commitment_binds` says `C` is injective, so every
`Commitment Comm` exhibits an injection `Record ↪ Comm`: the codomain is at least
as large as the entire record space. A digest space — a codomain *smaller* than
`Record` — therefore admits no `Commitment` at all, and no construction can supply
one. `Bool` is the smallest digest space and settles the general shape: one entry
already makes the record space larger than any two-element codomain. -/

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

/-- The chain closed at the smallest digest space: uniform soundness forces
    injectivity, and `Bool` receives no injection from `Record`. So a one-bit digest
    hosts no uniformly-sound offline verification — and the obstruction is *soundness
    itself*, not a missing construction. Extension proofs at prefix growth force the
    same injectivity via `prefix_commitment_binds`; here it is uniform snapshot soundness,
    the other hypothesis that entails it, so nothing is assumed about the commitment
    beyond what snapshot verification is asked to deliver. -/
theorem no_uniform_soundness_over_bool (e : Entry) (Cw : Record Entry → Bool)
    (huniform : ∀ ψ : Record Entry → Prop, ∃ (Proof : Type) (V : Bool → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) : False :=
  no_injection_record_to_bool e Cw (binding_forced_of_uniform_soundness Cw huniform)

/-- **No finite digest is uniformly sound.** Uniform soundness forces the
    commitment function to be injective (`binding_forced_of_uniform_soundness`),
    and the records `[]`, `[e]`, `[e, e]`, … are infinitely many, so no finite
    codomain, listed by `l`, receives them all. -/
theorem no_uniform_soundness_finite (e : Entry) {Comm : Type} (l : List Comm)
    (hl : ∀ c, c ∈ l) (Cw : Record Entry → Comm)
    (huniform : ∀ ψ : Record Entry → Prop, ∃ (Proof : Type) (V : Comm → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) : False := by
  -- Pigeonhole: no injection from `Nat` lands in a list.
  have key : ∀ (l : List Comm) (f : Nat → Comm), (∀ m n, f m = f n → m = n) →
      (∀ n, f n ∈ l) → False := by
    intro l
    induction l with
    | nil => intro f _ hf; exact absurd (hf 0) (by simp)
    | cons a t ih =>
      intro f hinj hf
      by_cases ha : ∃ n₀, f n₀ = a
      · obtain ⟨n₀, hn₀⟩ := ha
        let g : Nat → Comm := fun n => f (if n < n₀ then n else n + 1)
        have hskip : ∀ n, (if n < n₀ then n else n + 1) ≠ n₀ := by
          intro n; split <;> omega
        refine ih g (fun m n h => ?_) (fun n => ?_)
        · have := hinj _ _ h
          split at this <;> split at this <;> omega
        · rcases List.mem_cons.mp (hf (if n < n₀ then n else n + 1)) with h | h
          · exact absurd (hinj _ _ (h.trans hn₀.symm)) (hskip n)
          · exact h
      · exact ih f hinj fun n => (List.mem_cons.mp (hf n)).resolve_left fun h => ha ⟨n, h⟩
  have hbind := binding_forced_of_uniform_soundness Cw huniform
  exact key l (fun n => Cw (List.replicate n e))
    (fun m n h => by simpa using congrArg List.length (hbind _ _ h)) (fun n => hl _)

/-- Non-vacuity for `collisionCommitment`, and a commitment whose `C` is not `id`:
    `Option.some` is injective into a codomain that is not `Record`, so distinctness
    from `idCommitment` is by type rather than by an entry-alphabet assumption the
    model does not license. It is an *expanding* commitment — which is as far as any
    `Commitment` can move from `id`, incompressibility being a theorem. -/
def optionCommitment : Commitment (prefixGrowth Entry) (Option (Record Entry)) :=
  collisionCommitment (prefixGrowth Entry) Option.some (fun _ _ h => Option.some.inj h)

end Factoring
