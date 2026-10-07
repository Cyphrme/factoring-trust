import Core
import Log.Calculus
import Evidence.Partition
import Evidence.Realization
import Evidence.Grounding

/-!
# Evidence.Endures — the artifact instance over the calculus's terms

`Evidence.Grades` grades the paper's sentences. This module grades parts of
an artifact whose payload is a term of the log's calculus
(`Factoring.Term`, built over the log's fold host, `Log.Calculus.foldHost`):
each term carries a **calculated bill**, its type `Term.ty`, computed from
its own form rather than declared. The domain's closure test is
`Evidence.billPaid Term.ty` (`Evidence.Grounding`): a part's bill is paid
exactly when its term's calculated type is full, nothing owed. Two claims of
the one model then meet, read at its two instances: that a part is closed,
over the evidence record, and that the term it carries denotes a claim that
endures — certifiable at a stratum `S`, hence determined
(`Factoring.Certifiable.determined`), and monotone over prefix growth. They
meet in one direction only.

* **Closed forces endurance** (`closed_endures`, and `standsOnSeeds_endures`
  for a list of roots standing on its seeds): the grade link
  (`Evidence.closed_iff_bills`) says a `closed` part's own term has an empty
  calculated bill, `t.ty = full`; the calculus's own soundness theorem
  (`Log.Calculus.full_endures`) says a full type denotes a claim certifiable
  at `S`, hence determined, and monotone. Two lines, not a new argument.
* **Endurance does not force closure** (`endures_not_closed`): a term can
  have an empty calculated bill — denote an enduring claim — on a part with
  no evidence, and that part is `anonymous`. The calculated bill says a term
  exists whose type is full; `closed` says, besides, that the part passes
  the domain's admission check (`wellFormed`), that an admitted vouch and an
  admitted corroboration are on record, and that every input beneath it is
  closed or a seed. The first is computed from the term's own form; the
  rest are facts about the artifact and what has been submitted, and no
  strengthening of the calculated bill supplies them. **By design, a part
  whose term still owes a watcher is never closed**, whatever evidence is
  recorded on it: no evidence item pays a bill `classify` does not compute
  as empty.

The bridge is this domain's, not the evidence record's: it holds because the
domain chose the calculated bill as its closure test. Under another domain's
closure test, a closed part says nothing about the endurance of anything.

## A computable domain

Unlike the classical domain this module once graded (a `Bool` deciding two
propositions with `Classical.propDecidable`, `noncomputable`), the calculated
bill is mechanical: `Term.ty` is a structural recursion over the term's own
shape, so `classify` evaluates. The bridge to the semantic conditions
(`Certifiable`, `Monotone`) is the calculus's own soundness theorem, proved
once per host (`Factoring.Term.sound`) and specialized at the log
(`Log.Calculus.full_endures`); it is not re-derived here.
-/

namespace Evidence.Endures

open Factoring Evidence Log.Calculus

universe u

variable {Entry Context Label Signer : Type} [DecidableEq Label]
variable {S : Stratum.{u}} {eR : S.Enc (Record Entry)} {eX : S.Enc Context}
variable {L : Lang Entry Context eR eX} (hS : S.Closed)

/-- **Closed forces endurance.** A part that `classify` closes, under the
    closure test `billPaid Term.ty`, carries a term whose own calculated
    bill the grade link (`Evidence.closed_iff_bills`) reads off its closure,
    applied at the part itself (`Evidence.self_mem_depclosure`): the term's
    type is full, so the calculus's soundness theorem
    (`Log.Calculus.full_endures`) says it denotes a claim certifiable at `S`
    and monotone; determination follows
    (`Factoring.Certifiable.determined`). -/
theorem closed_endures (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {m : Node (Term (foldHost L hS))}
    (h : classify wellFormed labelOf (billPaid Term.ty) P σ m = .closed) :
    ∃ i t inputs, m = .derived i t inputs ∧
      Certifiable S eR t.den ∧ Monotone (prefixGrowth Entry) t.den := by
  obtain ⟨hns, hall⟩ := (closed_iff_bills wellFormed labelOf Term.ty P σ m).mp h
  obtain ⟨i, t, inputs, hm, hbill, _, _⟩ :=
    (hall m (self_mem_depclosure m)).resolve_left (by simp [hns])
  exact ⟨i, t, inputs, hm, full_endures hS hOr hG t hbill⟩

/-- **Standing on its seeds, every part endures.** Under `StandsOnSeeds as`,
    every non-seed part `as` stands on carries a term that endures
    (`Evidence.standsOnSeeds_iff_every_nonseed_closed`, then
    `closed_endures`). -/
theorem standsOnSeeds_endures (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node (Term (foldHost L hS)))}
    (hT : StandsOnSeeds wellFormed labelOf (billPaid Term.ty) P σ as) :
    ∀ m ∈ parts as, m.seed? = false → ∃ i t inputs, m = .derived i t inputs ∧
      Certifiable S eR t.den ∧ Monotone (prefixGrowth Entry) t.den :=
  fun m hm hs => closed_endures hS wellFormed labelOf hOr hG P σ
    ((standsOnSeeds_iff_every_nonseed_closed _ _ _ P σ as).mp hT m hm hs)

/-! ## Endurance does not force closure

A trivial language at the oracle stratum: the oracle stratum makes every
verifier predicate and every admissible map hold (`Factoring.oracle`), so a
single fold code, tested by `True`, discharges `Lang`'s four theorems by
`trivial`, no structure on the fold needed at all. -/

def unitMonoid : Log.FoldMonoid Unit where
  op _ _ := ()
  e := ()
  assoc _ _ _ := rfl
  id_left _ := rfl
  id_right _ := rfl

def oracleLang (Entry Context : Type) :
    @Log.Calculus.Lang Entry Context Factoring.oracle () () where
  Code := Unit
  N _ := Unit
  eN _ := ()
  M _ := unitMonoid
  lift _ _ _ := ()
  TCode _ := Unit
  W _ _ := Unit
  eW _ _ := ()
  test _ _ := .log (fun _ => True)
  fold_fn _ := trivial
  test_dec _ _ := trivial
  take_fn _ := trivial
  len_dec _ := trivial

def oracleHost (Entry Context : Type) :
    Factoring.Host (Record Entry) Context (prefixGrowth Entry) Factoring.oracle () () :=
  Log.Calculus.foldHost (oracleLang Entry Context) Factoring.oracle_closed

/-- The structure-bearing presentation earning the full calculated type:
    a program atom (given = true, by being written in the language), tested
    `.log`, so determined, under ◆, so monotone — ⟨true, true, true⟩,
    whatever the test. Not `blind`: a blind presentation earns the weakest
    type, ⟨false, false, false⟩ (`Log.Calculus.blind_kind`), the opposite of
    what this witness needs. -/
def oracleTerm (Entry Context : Type) : Term (oracleHost Entry Context) :=
  .once (.atom (.program () () .whole))

/-- **Endurance does not force closure.** The term above has an empty
    calculated bill — it is written in a (trivial) language, so certifiable,
    and wrapped under ◆, so monotone — yet a part carrying it with no
    evidence, at the empty record, is `anonymous` under every well-formedness
    check, label, policy and set of inputs: `established` asks for an
    admitted vouch on record, and an empty record holds none. -/
theorem endures_not_closed :
    ∃ t : Term (oracleHost Entry Context),
      billPaid Term.ty t = true ∧
      ∀ (wellFormed : Term (oracleHost Entry Context) → Bool)
        (labelOf : Term (oracleHost Entry Context) → Label) (P : Policy Signer) (i : Nat)
        (inputs : List (Node (Term (oracleHost Entry Context)))),
        classify wellFormed labelOf (billPaid Term.ty) P []
          (.derived i (oracleTerm Entry Context) inputs) = .anonymous := by
  refine ⟨oracleTerm Entry Context, rfl, fun wellFormed labelOf P i inputs => ?_⟩
  have hest : established wellFormed labelOf P ([] : EvidenceRecord Signer Label) i
      (oracleTerm Entry Context) = false := by simp [established]
  simp [classify, hest]

end Evidence.Endures
