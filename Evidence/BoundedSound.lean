import Evidence.Faults
import Evidence.Closure

/-!
# Evidence.BoundedSound — a sound bounded closure claims only what is valid

**Rank: structures (3), the evidence record.** A list of roots is bounded
when every part it stands on is a declared seed or a step offered as
entailed (`Bounded`), and the unentailed fault (`unentailedPart`) is such
a step whose domain check, `entails`, refuses it. Under a step check sound
for the content the payloads carry, a bounded closure free of that fault
claims only what holds at every record: every root's claim is true at every
record (`bounded_sound_valid`).

Leaves carry no content (`Node.claim` of a ground node is `True`), so a
seed asserts nothing and the whole claim of a closure is what its derived
steps add. A sound check makes each such step add nothing that its inputs
do not already give, so the claim holds wherever the inputs' claims do, and
by induction on the closure it holds everywhere (`claim_of_sound_steps`).
Validity is the strongest semantic form the claim can take: it holds at
every record, so it is entailed at every record by any compatibility
relation, and no sound refutation can land on it.
-/

namespace Evidence

variable {Payload R : Type}

/-- **Sound steps give a claim that holds everywhere.** If every derived step
    beneath `m` passes a step check sound for the payloads' content `ν`, the
    claim of `m` holds at every record. The induction follows `Node.claim`:
    a leaf asserts nothing, and a derived step's claim is its payload's
    content together with its inputs', which the sound check supplies from
    the inputs' claims. -/
theorem claim_of_sound_steps (ν : Payload → R → Prop)
    (entails : Payload → List (Node Payload) → Bool)
    (hsound : ∀ p xs x, entails p xs = true →
      (∀ q ∈ xs, q.claim ν x) → ν p x) :
    ∀ (m : Node Payload),
      (∀ k ∈ depclosure m, ∀ i p xs, k = .derived i p xs →
        entails p xs = true) →
      ∀ x, m.claim ν x
  | .ground i s, _, x => by simp [Node.claim]
  | .derived i p xs, hok, x => by
      rw [Node.claim]
      have hin : ∀ q ∈ xs, q.claim ν x := fun q hq =>
        claim_of_sound_steps ν entails hsound q
          (fun k hk => hok k (by
            rw [depclosure]; exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, hk⟩))) x
      exact ⟨hsound p xs x (hok _ (self_mem_depclosure _) i p xs rfl) hin,
        fun q _ => hin q.1 q.2⟩
termination_by m => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hq
  omega

/-- **A sound bounded closure claims only what holds everywhere.** Under a
    step check sound for the payloads' content, a bounded closure free of
    the unentailed fault has every root's claim true at every record. Each
    derived part is a step offered as entailed (`Bounded`), and being free
    of the fault, the check passes it, so `claim_of_sound_steps` applies
    beneath every root. -/
theorem bounded_sound_valid (defeasibleStep : Payload → Bool)
    (ν : Payload → R → Prop)
    (entails : Payload → List (Node Payload) → Bool)
    (hsound : ∀ p xs x, entails p xs = true →
      (∀ q ∈ xs, q.claim ν x) → ν p x)
    {as : List (Node Payload)} (hb : Bounded defeasibleStep as)
    (hf : ¬ SomePart
      (fun m => unentailedPart defeasibleStep entails m = true) as) :
    ∀ r ∈ as, ∀ x, r.claim ν x := by
  intro r hr x
  apply claim_of_sound_steps ν entails hsound r _ x
  intro k hk i p xs hk'
  have hkp : k ∈ parts as := mem_parts.mpr ⟨r, hr, hk⟩
  have hbk := hb k hkp
  subst hk'
  simp [boundedPart] at hbk
  cases he : entails p xs
  · exact absurd ⟨_, hkp, by simp [unentailedPart, hbk, he]⟩ hf
  · rfl

end Evidence
