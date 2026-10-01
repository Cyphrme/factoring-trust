import Core
import Evidence.Partition
import Evidence.Realization

/-!
# Evidence.Endures — the artifact instance over the list model's claims

`Evidence.Grades` grades the paper's sentences. This module grades claims of
the list model instead: each part of an artifact carries a claim
(`Factoring.Claim`) as its payload, and the domain's closure test asks that the
claim endure: certifiable at a stratum `S`, hence determined
(`Factoring.Certifiable.determined`), and monotone over prefix growth
(`endures`). Two claims of the one model then meet, read at its two
instances: that a part is closed, over the evidence record, and that the
part's own claim endures, over the log. They meet in one direction only.

* **Closed forces endurance** (`closed_endures`, and `standsOnSeeds_endures`
  for a list of roots standing on its seeds): a part `classify` closes carries a claim
  that is certifiable, hence determined, and monotone, because `classify`'s `closed`
  branch is guarded by the closure test
  (`Evidence.closed_passes_closureOk`).
* **Endurance does not force closure** (`endures_not_closed`): an enduring
  claim on a part with no evidence is `anonymous`. Endurance says a checker
  exists; `closed` says, besides, that the part passes the domain's admission
  check (`wellFormed`), that an admitted vouch and an admitted corroboration
  are on record, and that every input beneath it is closed or a seed. The
  first is a fact about the claim and the stratum, the rest facts about the
  artifact and what has been submitted, and no strengthening of the
  conditions supplies them.

The bridge is this domain's, not the evidence record's: it holds because
the domain chose endurance as its closure test. Under another domain's
closure test, a closed part says nothing about the endurance of anything.

## A classical domain

`Evidence`'s closure test is meant to be mechanical, a computable `Bool`
over the payload, so that `classify` evaluates. The three conditions are
propositions about arbitrary claims, with no decision procedure in general,
so `endures` decides its two classically (`Classical.propDecidable`) and is
`noncomputable`. The theorems here are statements about `classify`'s verdicts;
none of them is checked by evaluation.
-/

namespace Evidence.Endures

open Factoring Evidence

universe u

variable {Entry Context Label Signer : Type} [DecidableEq Label]
variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- The closure test: the part's claim endures, certifiable at `S` (hence
    determined) and monotone over prefix growth, decided classically. -/
noncomputable def endures (φ : Claim Entry Context) : Bool :=
  @decide (Certifiable S eR φ ∧ Monotone (prefixGrowth Entry) φ)
    (Classical.propDecidable _)

variable {S eR}

/-- **Closed forces endurance.** A part that `classify` closes, under the
    closure test `endures`, carries a claim that is certifiable at `S` and
    monotone; determination follows (`Factoring.Certifiable.determined`). -/
theorem closed_endures (wellFormed : Claim Entry Context → Bool)
    (labelOf : Claim Entry Context → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) {m : Node (Claim Entry Context)}
    (h : classify wellFormed labelOf (endures S eR) P σ m = .closed) :
    ∃ i φ inputs, m = .derived i φ inputs ∧
      Certifiable S eR φ ∧ Monotone (prefixGrowth Entry) φ := by
  cases m with
  | ground i s => exact absurd h (ground_never_closed _ _ _ P σ i s)
  | derived i φ inputs =>
      have hc := closed_passes_closureOk _ _ _ P σ i φ inputs h
      exact ⟨i, φ, inputs, rfl, by simpa [endures] using hc⟩

/-- **Standing on its seeds, every part endures.** Under `StandsOnSeeds as`,
    every non-seed part `as` stands on carries an enduring claim
    (`Evidence.standsOnSeeds_iff_every_nonseed_closed`, then `closed_endures`). -/
theorem standsOnSeeds_endures (wellFormed : Claim Entry Context → Bool)
    (labelOf : Claim Entry Context → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) {as : List (Node (Claim Entry Context))}
    (hT : StandsOnSeeds wellFormed labelOf (endures S eR) P σ as) :
    ∀ m ∈ parts as, m.seed? = false → ∃ i φ inputs, m = .derived i φ inputs ∧
      Certifiable S eR φ ∧ Monotone (prefixGrowth Entry) φ :=
  fun m hm hs => closed_endures wellFormed labelOf P σ
    ((standsOnSeeds_iff_every_nonseed_closed _ _ _ P σ as).mp hT m hm hs)

/-- **Endurance does not force closure.** The claim true everywhere endures at
    the oracle stratum, yet a part carrying it with no evidence is
    `anonymous`, under every well-formedness check, label, policy and set of
    inputs: `established`
    asks for an admitted vouch on record, and an empty record holds none. -/
theorem endures_not_closed :
    ∃ φ : Claim Entry Context,
      (Certifiable oracle () φ ∧ Monotone (prefixGrowth Entry) φ) ∧
      ∀ (wellFormed : Claim Entry Context → Bool) (labelOf : Claim Entry Context → Label)
        (P : Policy Signer) (i : Nat) (inputs : List (Node (Claim Entry Context))),
        classify wellFormed labelOf (endures oracle ()) P [] (.derived i φ inputs) = .anonymous := by
  refine ⟨fun _ _ => True, ⟨(oracle_certifiable_iff _).mpr fun _ _ _ => Iff.rfl,
    fun _ _ _ h _ => h⟩, fun wellFormed labelOf P i inputs => ?_⟩
  have hest : established wellFormed labelOf P ([] : EvidenceRecord Signer Label) i
      (fun _ _ => True) = false := by simp [established]
  simp [classify, hest]

end Evidence.Endures
