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
each term carries its **calculated type** `Term.ty`, computed from its own
form rather than declared. The domain's closing check is
`Evidence.owesNothing Term.ty` (`Evidence.Grounding`): a part passes it
exactly when its term's calculated type is full, so the term owes nothing.
Two claims of the one model then meet, read at its two instances: that a
part is closed, over the evidence record, and that the term it carries
denotes a claim enduringly verifiable — certifiable at a stratum `S`, hence
determined (`Factoring.Certifiable.determined`), and monotone over prefix
growth. They meet in one direction only.

* **Closed forces enduring verification** (`closed_endures`, and
  `standsOnSeeds_endures` for a list of roots standing on its seeds): the
  grade link (`Evidence.closed_iff_owes_nothing`) says a `closed` part's own
  term owes nothing, `t.ty = Profile.full`; the calculus's own soundness
  theorem (`Log.Calculus.full_endures`) says a full type denotes a claim
  certifiable at `S`, hence determined, and monotone. Two lines, not a new
  argument.
* **The converse fails** (`endures_not_closed`): a term can owe nothing,
  and so denote a claim enduringly verifiable, on a part with no evidence,
  and that part is `anonymous`. Besides the full type, `closed` says that
  the part passes the domain's admission check (`wellFormed`), that an
  admitted vouch and an admitted corroboration are on record, and that
  every input beneath it is closed or a seed. The type is computed from the
  term's own form; the rest are facts about the artifact and what has been submitted, and no
  strengthening of the calculated type supplies them. **By design, a part
  whose term still owes a watcher is never closed**, whatever evidence is
  recorded on it: no evidence changes the type the closing check reads.

That closed forces enduring verification is this domain's, not the
evidence record's: it holds because the domain chose `owesNothing Term.ty`
as its closing check. Under another domain's closing check, a closed part
says nothing about enduring verification.

## A computable domain

The calculated type is mechanical: `Term.ty` is a structural recursion over
the term's own shape, so `classify` evaluates, with no classical decision
of the semantic conditions. What links it to the semantic conditions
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

/-- **Closed forces enduring verification.** A part that `classify`
    closes, under the closing check `owesNothing Term.ty`, carries a term
    whose calculated type the grade link (`Evidence.closed_iff_owes_nothing`)
    reads, applied at the part itself (`Evidence.self_mem_depclosure`): the
    term's type is full, so the calculus's soundness theorem
    (`Log.Calculus.full_endures`) says it denotes a claim certifiable at `S`
    and monotone; determination follows
    (`Factoring.Certifiable.determined`). -/
theorem closed_endures (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {m : Node (Term (foldHost L hS))}
    (h : classify wellFormed labelOf (owesNothing Term.ty) P σ m = .closed) :
    ∃ i t inputs, m = .derived i t inputs ∧
      Certifiable S eR t.den ∧ Monotone (prefixGrowth Entry) t.den := by
  obtain ⟨hns, hall⟩ := (closed_iff_owes_nothing wellFormed labelOf Term.ty P σ m).mp h
  obtain ⟨i, t, inputs, hm, hfull, _, _⟩ :=
    (hall m (self_mem_depclosure m)).resolve_left (by simp [hns])
  exact ⟨i, t, inputs, hm, full_endures hS hOr hG t hfull⟩

/-- **Standing on its seeds, every non-seed part carries a claim
    enduringly verifiable.** Under `StandsOnSeeds as`, every non-seed part
    `as` stands on carries a term whose claim is certifiable and monotone
    (`Evidence.standsOnSeeds_iff_every_nonseed_closed`, then
    `closed_endures`). -/
theorem standsOnSeeds_endures (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node (Term (foldHost L hS)))}
    (hT : StandsOnSeeds wellFormed labelOf (owesNothing Term.ty) P σ as) :
    ∀ m ∈ parts as, m.seed? = false → ∃ i t inputs, m = .derived i t inputs ∧
      Certifiable S eR t.den ∧ Monotone (prefixGrowth Entry) t.den :=
  fun m hm hs => closed_endures hS wellFormed labelOf hOr hG P σ
    ((standsOnSeeds_iff_every_nonseed_closed _ _ _ P σ as).mp hT m hm hs)

/-- **Standing on the seeds, the closure owes nothing.** Every derived part
    the roots stand on carries a term of the full type: each is closed
    (`standsOnSeeds_iff_every_nonseed_closed`), and the grade link
    (`closed_iff_owes_nothing`) reads a closed part's own type as full. -/
theorem standsOnSeeds_parts_full (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) {as : List (Node (Term (foldHost L hS)))}
    (hT : StandsOnSeeds wellFormed labelOf (owesNothing Term.ty) P σ as) :
    ∀ m ∈ parts as, ∀ i u inputs, m = .derived i u inputs → u.ty = Profile.full := by
  rintro m hm i u inputs rfl
  have hc := (standsOnSeeds_iff_every_nonseed_closed _ _ _ P σ as).mp hT _ hm rfl
  obtain ⟨_, hall⟩ := (closed_iff_owes_nothing wellFormed labelOf Term.ty P σ _).mp hc
  obtain ⟨_, _, _, hm', hf, _, _⟩ :=
    (hall _ (self_mem_depclosure _)).resolve_left (by simp [Node.seed?])
  cases hm'
  exact hf

/-- **Standing on its seeds, the closure owes nothing, and its one claim
    verifies enduringly.** Each claim carries its own new term and points to
    the claims it rests on; its type is its own met with theirs
    (`Term.ty`), so the closure owes nothing exactly when every claim in it
    does (`Factoring.all_full`). Let `t` and `us` be terms carried by
    non-seed parts of `as`, and `Term.all us t` the citation of `us` by `t`.
    If `as` stands on its seeds, each such part is closed
    (`standsOnSeeds_iff_every_nonseed_closed`), so each term is full
    (`Evidence.closed_iff_owes_nothing`) and the citation is full
    (`all_full`); the single claim it denotes is certifiable and monotone
    (`Log.Calculus.full_endures`). -/
theorem standsOnSeeds_all_full (wellFormed : Term (foldHost L hS) → Bool)
    (labelOf : Term (foldHost L hS) → Label) (hOr : S.DecOr)
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2))
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node (Term (foldHost L hS)))}
    (hT : StandsOnSeeds wellFormed labelOf (owesNothing Term.ty) P σ as)
    (t : Term (foldHost L hS)) (us : List (Term (foldHost L hS)))
    (hp : ∀ u ∈ t :: us, ∃ i inputs, Node.derived i u inputs ∈ parts as) :
    (Term.all us t).ty = Profile.full ∧
      Certifiable S eR (Term.all us t).den ∧ Monotone (prefixGrowth Entry) (Term.all us t).den := by
  have hfull : ∀ u ∈ t :: us, u.ty = Profile.full := fun u hu => by
    obtain ⟨i, inputs, hm⟩ := hp u hu
    exact standsOnSeeds_parts_full hS wellFormed labelOf P σ hT _ hm i u inputs rfl
  have h := (all_full t us).mpr
    ⟨hfull t (List.mem_cons_self ..), fun u hu => hfull u (List.mem_cons_of_mem _ hu)⟩
  exact ⟨h, full_endures hS hOr hG _ h⟩

/-! ## The converse fails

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
  measure _ _ := ()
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
    `.log`, so determined, under ◆, so monotone — `Profile.full`,
    whatever the test. Not `blind`: a blind presentation earns the weakest
    type, ⟨false, false, false⟩ (`Log.Calculus.blind_kind`), the opposite of
    what this example needs. -/
def oracleTerm (Entry Context : Type) : Term (oracleHost Entry Context) :=
  .once (.atom (.program () () .whole))

/-- **Enduring verification does not force a part closed.** The term above owes
    nothing — it is written in a (trivial) language, so certifiable, and
    wrapped under ◆, so monotone — yet a part carrying it with no evidence,
    at the empty evidence record, is `anonymous` under every well-formedness
    check, label, policy and set of inputs: `established` asks for an
    admitted vouch on record, and an empty record holds none. -/
theorem endures_not_closed :
    ∃ t : Term (oracleHost Entry Context),
      owesNothing Term.ty t = true ∧
      ∀ (wellFormed : Term (oracleHost Entry Context) → Bool)
        (labelOf : Term (oracleHost Entry Context) → Label) (P : Policy Signer) (i : Nat)
        (inputs : List (Node (Term (oracleHost Entry Context)))),
        classify wellFormed labelOf (owesNothing Term.ty) P [] (.derived i t inputs) = .anonymous := by
  refine ⟨oracleTerm Entry Context, rfl, fun wellFormed labelOf P i inputs => ?_⟩
  have hest : established wellFormed labelOf P ([] : EvidenceRecord Signer Label) i
      (oracleTerm Entry Context) = false := by simp [established]
  simp [classify, hest]

end Evidence.Endures
