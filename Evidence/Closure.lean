import Evidence.Grounding
import Evidence.Endures

/-!
# Evidence.Closure — a closure is one claim, and standing on the seeds verifies it

**Rank: structures (3), the evidence record.** This is the coupling
corollary. Endurance is the foundation's and the calculus's: the
characterization (`verifiable_iff_certifiable_monotone`) and the calculus's
soundness (`Log.Calculus.full_endures`), through the maps' conjunction rules
(`Factoring.certifiable_and`, `Factoring.and_monotone`). The evidence record
says only who stands behind the parts, and the closing check couples the two,
a check forced to be "owes nothing" (`Effective.Language.owesNothing_forced`)
once it reads the calculated type alone. Flattening (`claim_iff_closure`,
`roots_iff_parts`) is a theorem of this structure; `standsOnSeeds_verifiable`
is a corollary of the two lower-rank results it names, and
`Evidence.Endures.endures_not_closed` shows the coupling is one way: who
stands and whether the claim endures are independent.

A part carries only its own new content and points to the parts it rests on.
Its **claim** is its own content together with, by the pointer, the claim of
every input (`Node.claim`); the pointer binds, and what each part adds is
only its own (`Node.own`). Flattening says what that definition amounts to:
the claim of a part is the conjunction of the own contents over everything it
stands on (`claim_iff_closure`), and the claim of a list of roots is that
conjunction over `parts` (`roots_iff_parts`). A part shared by two roots
counts once, because the right side quantifies over membership.

Over the calculus's terms this is the closure's one claim, and standing on
the seeds is its owing nothing: every derived part's own term has the full
type (`Endures.standsOnSeeds_parts_full`), so each denotes a claim
certifiable from the record alone and monotone
(`Log.Calculus.full_endures`), the conjunction of finitely many such claims
is again both (`Factoring.certifiable_and`, `Factoring.and_monotone`), and
the characterization (`verifiable_iff_certifiable_monotone`) makes it
enduring (`standsOnSeeds_verifiable`). A full type is determined, so the
context at which the terms are read is immaterial; any one serves.
-/

namespace Evidence

open Factoring Log.Calculus

/-! ## Flattening -/

section Flattening

variable {Payload R : Type}

/-- A part's own content: its payload's claim. A leaf has none. -/
def Node.own (ν : Payload → R → Prop) : Node Payload → R → Prop
  | .ground .., _ => True
  | .derived _ p _, x => ν p x

/-- A part's claim: its own content and, by the pointer, the claim of every
    input. A leaf's claim is trivial. -/
def Node.claim (ν : Payload → R → Prop) : Node Payload → R → Prop
  | .ground .., _ => True
  | .derived _ p inputs, x => ν p x ∧ ∀ q ∈ inputs.attach, Node.claim ν q.1 x
termination_by m => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem q.2
  omega

/-- **Flattening.** A part's claim is the conjunction of the own contents of
    everything it stands on: the pointer binds each part to the closure
    beneath it, so no content is counted twice or missed. -/
theorem claim_iff_closure (ν : Payload → R → Prop) :
    ∀ (m : Node Payload) (x : R), m.claim ν x ↔ ∀ n ∈ depclosure m, n.own ν x
  | .ground i s, x => by simp [Node.claim, depclosure, Node.own]
  | .derived i p inputs, x => by
      rw [Node.claim, depclosure]
      simp only [List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
      constructor
      · rintro ⟨hp, hin⟩
        refine ⟨hp, ?_⟩
        rintro n ⟨⟨q, hq⟩, -, hn⟩
        exact (claim_iff_closure ν q x).mp (hin ⟨q, hq⟩ (List.mem_attach _ _)) n hn
      · rintro ⟨hp, hall⟩
        exact ⟨hp, fun ⟨q, hq⟩ _ => (claim_iff_closure ν q x).mpr fun n hn =>
          hall n ⟨⟨q, hq⟩, List.mem_attach _ _, hn⟩⟩
termination_by m => sizeOf m
decreasing_by
  all_goals simp_wf
  all_goals
    have := List.sizeOf_lt_of_mem hq
    omega

/-- **The roots' claim is the conjunction over everything they stand on.**
    The claim of a list of roots is the own content of each part of
    `parts`, once. -/
theorem roots_iff_parts (ν : Payload → R → Prop) (as : List (Node Payload)) (x : R) :
    (∀ r ∈ as, r.claim ν x) ↔ ∀ n ∈ parts as, n.own ν x := by
  simp only [mem_parts]
  constructor
  · rintro h n ⟨r, hr, hn⟩
    exact (claim_iff_closure ν r x).mp (h r hr) n hn
  · intro h r hr
    exact (claim_iff_closure ν r x).mpr fun n hn => h n ⟨r, hr, hn⟩

end Flattening

/-! ## Standing on the seeds: the closure owes nothing -/

section Standing

open Endures

universe u

variable {Entry Context Label Signer : Type} [DecidableEq Label]
variable {S : Stratum.{u}} {eR : S.Enc (Record Entry)} {eX : S.Enc Context}
variable {L : Lang Entry Context eR eX} (hS : S.Closed)

/-- A finite conjunction of certifiable, monotone claims, joined to one such
    claim, is certifiable and monotone. The trivial own content of a leaf
    changes nothing. -/
private theorem conj_certifiable_monotone {Payload : Type} {G : Growth (Record Entry)}
    (hS : S.Closed) (ν : Payload → Record Entry → Prop) :
    ∀ (l : List (Node Payload)),
      (∀ n ∈ l, ∀ i p xs, n = .derived i p xs →
        Certifiable S eR (fun w (_ : Unit) => ν p w) ∧ Monotone G (fun w (_ : Unit) => ν p w)) →
      ∀ ψ : Record Entry → Prop,
      Certifiable S eR (fun w (_ : Unit) => ψ w) → Monotone G (fun w (_ : Unit) => ψ w) →
      Certifiable S eR (fun w (_ : Unit) => ψ w ∧ ∀ n ∈ l, n.own ν w) ∧
        Monotone G (fun w (_ : Unit) => ψ w ∧ ∀ n ∈ l, n.own ν w)
  | [], _, ψ, hc, hm => by simpa using And.intro hc hm
  | .ground i s :: l, h, ψ, hc, hm => by
      simpa [Node.own] using conj_certifiable_monotone hS ν l
        (fun n hn => h n (List.mem_cons_of_mem _ hn)) ψ hc hm
  | .derived i p inputs :: l, h, ψ, hc, hm => by
      have hp := h _ (List.mem_cons_self ..) i p inputs rfl
      have := conj_certifiable_monotone hS ν l
        (fun n hn => h n (List.mem_cons_of_mem _ hn)) (fun w => ψ w ∧ ν p w)
        (certifiable_and hS hc hp.1) (and_monotone hm hp.2)
      simpa [Node.own, and_assoc] using this

/-- **…and the roots' claim is enduring.** A corollary of the
    characterization, `verifiable_iff_certifiable_monotone`, and of the
    calculus's soundness, `Log.Calculus.full_endures`. The roots stand on
    their seeds, and some part they stand on is derived (a closure of leaves
    alone claims the empty conjunction, which no certificate at an arbitrary
    closed stratum can decide). Then the conjunction of the own terms of
    everything they stand on, read at any context `z`, is verifiable at the
    stratum for the log's growth, over any commitment function `κ` the
    stratum computes and whose values it compares, cohesive along that
    growth (at the log, binding, `prefix_cohesive_iff_binding`): each term
    is full, hence certifiable and monotone, finite conjunction preserves
    both, and the characterization (`verifiable_iff_certifiable_monotone`)
    turns the pair into a verifier. No extension check enters. -/
theorem standsOnSeeds_verifiable (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR)
      (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    {Comm : Type} {eC : S.Enc Comm} (κ : Record Entry → Comm)
    (hC : S.Fn eR eC κ) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hcoh : Cohesive (prefixGrowth Entry) κ)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node (Term (foldHost L hS)))}
    (hT : StandsOnSeeds wellFormed labelOf (owesNothing Term.ty) P σ as)
    (hd : ∃ m ∈ parts as, ∃ i u inputs, m = .derived i u inputs) (z : Context) :
    Verifiable S eC κ (prefixGrowth Entry).grow
      (fun x (_ : Unit) => ∀ r ∈ as, r.claim (fun u y => u.den y z) x) := by
  have hfull := standsOnSeeds_parts_full hS wellFormed labelOf P σ hT
  have hν : ∀ u : Term (foldHost L hS), u.ty = Profile.full →
      Certifiable S eR (fun w (_ : Unit) => u.den w z) ∧
        Monotone (prefixGrowth Entry) (fun w (_ : Unit) => u.den w z) := fun u hu => by
    obtain ⟨⟨W, eW, Chk, hdec, h⟩, hm⟩ := full_endures hS hOr hG u hu
    exact ⟨⟨W, eW, Chk, hdec, fun w _ => h w z⟩, fun w w' _ hw hg => hm w w' z hw hg⟩
  obtain ⟨m, hm, i, u, inputs, rfl⟩ := hd
  have hmem : ∀ n ∈ parts as, ∀ i u inputs, n = .derived i u inputs →
      Certifiable S eR (fun w (_ : Unit) => u.den w z) ∧
        Monotone (prefixGrowth Entry) (fun w (_ : Unit) => u.den w z) :=
    fun n hn i u inputs h => hν u (hfull n hn i u inputs h)
  obtain ⟨hc, hm'⟩ := conj_certifiable_monotone hS (fun u y => u.den y z) (parts as) hmem
    (fun w => u.den w z) (hmem _ hm i u inputs rfl).1 (hmem _ hm i u inputs rfl).2
  refine (verifiable_iff_certifiable_monotone hS κ hC hEq hcoh _).mpr ⟨?_, ?_⟩
  · refine certifiable_congr (fun w _ => ?_) hc
    rw [roots_iff_parts]
    exact ⟨fun h => ⟨h _ hm, h⟩, fun h => h.2⟩
  · intro w w' ξ h hg
    have hh := (roots_iff_parts _ as w).mp h
    exact (roots_iff_parts _ as w').mpr (hm' w w' ξ ⟨hh _ hm, hh⟩ hg).2

end Standing

end Evidence
