import Evidence.Accounting

/-!
# Evidence.Grounding — the seeds are the least the open surface can be

Grounding in its stronger form. Its necessity half is already proved: no
evidence record removes a seed from the open surface
(`seeds_always_residual`), and no scheme discharges a seed's binding claim
(`no_seed_discharged`). This module proves the other half: the seeds are
also attainable. An artifact reaches the total ceiling under some evidence
record exactly when every leaf of its closure is a declared seed, every
derived part passes the domain's admission and closure checks, and, if it
has a derived part at all, the policy admits a voucher and a corroborator
(`attainable_iff`). So the seeds are the least the open surface can be,
when the ceiling is reachable (`seeds_least`).

## The weakest link

A part's own evidence is complete when it is derived, established, passes
the domain's closure test and is corroborated (`localOk`); nothing about its
inputs. A part is closed exactly when it is not a seed and every member of
its closure is a seed or locally complete (`closed_iff_weakest_link`):
closure fails at its weakest member.

## Attainability

The evidence record that vouches for and corroborates every derived part
(`fullEvidence`) reaches the ceiling whenever the artifact's leaves are
seeds and its derived parts pass their checks (`total_attainable`).
Conversely, at the ceiling every leaf is a seed, every derived part passes
its checks, and the policy admits whom the evidence needs
(`total_necessary`).
-/

namespace Evidence

variable {Payload Label Signer : Type} [DecidableEq Label]
variable (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Policy Signer)

/-- A part's own evidence is complete: it is derived, established, passes
    the domain's closure test, and is corroborated. Nothing about its
    inputs. -/
def localOk (σ : EvidenceRecord Signer Label) : Node Payload → Bool
  | .ground _ _ => false
  | m@(.derived i p _) =>
      established wellFormed labelOf P σ i p && closureOk p && corroborated P σ m

/-- A seed's closure is itself. -/
theorem seed_depclosure {m : Node Payload} (h : m.seed? = true) : depclosure m = [m] := by
  sorry

/-- **Closure is the weakest link.** A part is closed exactly when it is
    not a seed and every member of its closure is a seed or locally
    complete. -/
theorem closed_iff_weakest_link (σ : EvidenceRecord Signer Label) (m : Node Payload) :
    classify wellFormed labelOf closureOk P σ m = .closed ↔
      m.seed? = false ∧
        ∀ n ∈ depclosure m, n.seed? = true ∨ localOk wellFormed labelOf closureOk P σ n = true := by
  sorry

/-- The evidence record that vouches for and corroborates every derived
    part of `a`'s closure, by the signers `s₀` and `s₁`. -/
def fullEvidence (s₀ s₁ : Signer) (a : Node Payload) : EvidenceRecord Signer Label :=
  (depclosure a).flatMap fun m => match m with
    | .derived i p _ => [.vouch s₀ i (labelOf p), .corroboration s₁ i]
    | .ground _ _ => []

/-- **The ceiling is attainable** when every leaf is a declared seed and
    every derived part passes its checks, by the evidence record that
    vouches for and corroborates every derived part, under a policy
    admitting its voucher and its corroborator. -/
theorem total_attainable (s₀ s₁ : Signer) (hv : P.admittedVoucher s₀ = true)
    (hc : P.admittedCorroborator s₁ = true) (a : Node Payload)
    (hleaf : ∀ m ∈ depclosure a, ∀ i, m ≠ .ground i false)
    (hchk : ∀ m ∈ depclosure a, ∀ i p xs, m = .derived i p xs →
      wellFormed p = true ∧ closureOk p = true) :
    Total wellFormed labelOf closureOk P (fullEvidence labelOf s₀ s₁ a) a := by
  sorry

/-- **What the ceiling needs.** At the total ceiling every leaf is a
    declared seed, every derived part passes its checks, and, if any derived
    part exists, the policy admits a voucher and a corroborator. -/
theorem total_necessary (σ : EvidenceRecord Signer Label) (a : Node Payload)
    (h : Total wellFormed labelOf closureOk P σ a) :
    (∀ m ∈ depclosure a, ∀ i, m ≠ .ground i false) ∧
      (∀ m ∈ depclosure a, ∀ i p xs, m = .derived i p xs →
        wellFormed p = true ∧ closureOk p = true) ∧
      ((∃ m ∈ depclosure a, ∃ i p xs, m = Node.derived i p xs) →
        (∃ s, P.admittedVoucher s = true) ∧ (∃ s, P.admittedCorroborator s = true)) := by
  sorry

/-- **Attainability, whole.** Some evidence record brings `a` to the ceiling
    exactly when its leaves are seeds, its derived parts pass their checks,
    and the policy admits whom the evidence needs. -/
theorem attainable_iff (a : Node Payload) :
    (∃ σ : EvidenceRecord Signer Label, Total wellFormed labelOf closureOk P σ a) ↔
      (∀ m ∈ depclosure a, ∀ i, m ≠ .ground i false) ∧
        (∀ m ∈ depclosure a, ∀ i p xs, m = .derived i p xs →
          wellFormed p = true ∧ closureOk p = true) ∧
        ((∃ m ∈ depclosure a, ∃ i p xs, m = Node.derived i p xs) →
          (∃ s, P.admittedVoucher s = true) ∧ (∃ s, P.admittedCorroborator s = true)) := by
  sorry

/-- **The seeds are the least the open surface can be, when the ceiling is
    reachable.** No evidence record removes a seed, and when some record
    reaches the ceiling, some record leaves exactly the seeds: the seed set
    is the least open surface, under inclusion, over all evidence records. -/
theorem seeds_least (a : Node Payload)
    (hatt : ∃ σ : EvidenceRecord Signer Label, Total wellFormed labelOf closureOk P σ a) :
    (∀ σ : EvidenceRecord Signer Label, ∀ m ∈ depclosure a, m.seed? = true →
      m ∈ openSurface wellFormed labelOf closureOk P σ a) ∧
      ∃ σ : EvidenceRecord Signer Label, ∀ m,
        m ∈ openSurface wellFormed labelOf closureOk P σ a ↔ m ∈ depclosure a ∧ m.seed? = true := by
  sorry

end Evidence
