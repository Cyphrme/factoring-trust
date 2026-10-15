import Core.Foundation.Characterization

/-!
# Core.Given.Signature — why is the model what it is?

**Rank: the given (1).** The foundation stated the problem by a record, a
context, a way the record grows, a commitment function, and a verifier's
power (`Core.Foundation.Model`), and answered it (`characterization_cohesive`,
the representation theorem). This module reads that answer to justify the
problem's statement, and contributes no theorem of its own: the rest of the
given asks what the commitment function and the growth must be for the
answer to hold, and this table says, component by component, why each is
there. It shows that the model has no other free choice: every component is
forced by a theorem, absorbed into another, one of the three parameters (the
split, the power, the reach), a clause of the question, the first grant, or a
clause of the verifier's running; one premise more serves only the results about
disjunction, and the extension check belongs to the deployed instance, not
to the model. Beside the model, some secondary results are stated over a
narrower growth, and the existence results need a domain rich enough to
exhibit them; the table names these as scope. It classes each component and
each hypothesis the pinned statements carry, and names what classes it; the
claim itself is the input, and append-only, the last row, is not a
component.

| Component | Kind | Why |
|:--|:--|:--|
| The claim `φ : R → X → Prop` | input | Arbitrary: what is asked, not a choice of the model. |
| The split into the record and the context | forced that it exists; where it falls is a parameter, the split | A verifier's verdict factors through what it holds, the record (`Verifiable.collapse`), and a claim it decides is determined (`Certifiable.determined`). Where the split falls is the context type's parameter, below. |
| Binding of a commitment, the injectivity of its function | forced, for a preorder exactly where growth is antisymmetric; in general exactly where growth separates records by their neighbourhoods | `binding_iff_antisymm` and `binding_iff_nbhd_separates` (`Core.Given.Deployed`): records a commitment identifies have the same growth neighbourhoods (`ker_nbhd`), and the neighbourhood quotient is itself a commitment (`nbhdCommitment`); for a preorder, neighbourhood equivalence is mutual growth (`nbhdEq_iff_mutual`). Separation is strictly weaker than antisymmetry (`triadGrowth_not_antisymm`, `every_commitment_binds`). At the log, `prefix_commitment_binds` (`Core.Given.AtTheLog`). |
| The commitment function | absorbed | The verdict reads it only through the grant (`verifiable_iff_pullback`, `oracle_cohesive_iff`), and two functions that meet a setting's premises give every claim the same verdict there (`verdictAt_commitment_invariant`). A commitment's function identifies only records with the same growth neighbourhoods (`ker_nbhd`); for a preorder, records that grow into each other (`Commitment.ker'`). |
| What a domain records | absorbed | Every design is the bare record over its designed record (`Core.Maps.DesignReduction`). |
| The context type `X` | parameter (the split) | What the verifier cannot see. Where it has one value, determination is vacuous (`subsingleton_context_trivializes`). |
| The growth relation | parameter (the reach) | Whether and how the record changes: any reflexive relation, transitive or not. |
| The stratum `S`, with its encodings | parameter (the power) | What the verifier can compute; the oracle is its trivial value. |
| Reflexivity of growth | question | Deciding a claim about the record covers the committed record itself. |
| Cohesion of the commitment function along the reach | grant | The first grant: records the commitment function identifies are joined by the closure of growth (`Cohesive`). It is necessary at the oracle (`oracle_cohesive_iff`) and binding at equality (`cohesive_discrete_iff_binding`). |
| The extension check | deployed instance | Read only by the deployed verifier, never by a verdict (`verifiable_iff_pullback`). An extension check exact for the growth exists exactly when the commitment function identifies only neighbourhood-equivalent records (`commitment_iff_ker_nbhd`), and it supplies the grant (`Commitment.cohesive`, `deployed_instance`). |
| Offline, deterministic, error-free acceptance, sound against every certificate | question | That is what "an offline verifier decides" means (`Scheme`). |
| Injectivity of the commitment function on the equality lines (`hbind`) | grant | The first grant read at the discrete growth (`cohesive_discrete_iff_binding`). |
| Decided equality on commitments (`hEq`), on contexts (`hEqX`), on designed values | the verifier runs | The stratum compares the committed values a verifier reads (`Setting.Runs`): the commitment function's, the recorded one's from its two parts (`Stratum.Closed.dec_eq_prod`), the designed record's. |
| Certifiability closed under disjunction (`CertifiableOr`) | premise of the `∨` results | Used only by the results about `∨` (`Profile.Holds.or`). `Stratum` encodes pairs and not sums, so `Stratum.Closed` does not give it. |
| Transitivity of growth; down-linearity (`hlin`) | scope | Assumptions of the secondary results that use them (`binding_iff_antisymm`, `asOfAlong_monotone`, `divergence_monotone`); they restrict the growth setting, and the characterization uses neither. |
| Two distinct contexts (`hnt`), `[Nonempty Context]`, `[Denumerable Entry]`, `[Inhabited Entry]` | scope | Non-vacuity: the domain is rich enough to exhibit the existence results' witnesses. Over an empty context every claim is vacuously verifiable. |
| Append-only | not a component | Erasing nothing is forced only relative to a goal: every presence claim is enduring (`presence_endures_iff_erases_nothing`, `Core.Given.Erasure`). |

**Admissibility.** A setting is admissible when two clauses hold
(`Setting.Premises`, split by `premises_iff`). The grant
(`Setting.Grant`): the commitment function is cohesive along the setting's
reach, which along equality is binding. The verifier runs (`Setting.Runs`),
asked only at the stratum, in three hypotheses no theorem forces:

1. **`S.Closed`**: the verifier's power is closed under pairing,
   projection, composition and conjunction (`Stratum.Closed`);
2. **the stratum computes the commitment function**
   (`hC : S.Fn eR eC κ`);
3. **decided equality of committed values** (`hEq : S.Dec … (· = ·)`), and
   of contexts where they are recorded (`hEqX`).

The deployed verifier (`characterization`) decides its extension check in
the stratum (`hVC : S.Dec … Γ.VC`) in place of the third.

The three are not further parameters. They restrict the stratum's
admissible values, as a complexity class's closure does, and say that the
commitment function adds no power beyond the verifier's. At the identity
commitment function none is needed (`writeOnce_iff`). One premise more,
closure of certifiability under disjunction (`CertifiableOr`), is used only
by the results about `∨`.

**Records of entries.** The statements that quantify over entries, presence,
what growth erases and the lift (`Core.Maps.Image`), read records as
lists of entries (`Record`). Those are the places a general result reads the
record's shape, and they read only its entries.

**Necessity.** Each parameter of the model is needed: dropping the split,
the reach or the power lets a claim that owes trust read as verified,
shown at the computable stratum over the log
(`Effective.Profiles.each_parameter_moves`). Each profile of the three
conditions occurs, so the three vary independently
(`Effective.Profiles.cube_realized`).

The modules follow the table: `Core.Given.Deployed` for the
commitment's kernel, binding and the deployed instance, then
`Core.Given.Erasure` for the one row that is not a component, and
`Core.Given.AtTheLog` for the log.
-/
