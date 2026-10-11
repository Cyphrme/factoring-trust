import Core.Verification.Characterization

/-!
# Part 2: why is the model what it is?

Part 1 stated the problem by a record, a context, a way the record grows, a
commitment to that growth, and a verifier's power. This part shows that the
model has no other free choice: every component is forced by a theorem,
absorbed into another, one of three free settings, a clause of stating the
problem, a grant, or one of four premises of admissibility, the fourth used
only for disjunction. Beside the model, some secondary results are stated
over a narrower growth, and the existence results need a domain rich enough to
exhibit them; the table names these as scope. It classes each component and
each hypothesis the pinned statements carry, and names what classes it; the
claim itself is the input, and append-only, the last row, is not a
component.

| Component | Kind | Why |
|:--|:--|:--|
| The claim `φ : R → X → Prop` | input | Arbitrary: what is asked, not a choice of the model. |
| The split into the record and the context | forced that it exists; where it falls is a setting | A verifier's verdict factors through what it holds, the record (`Verifiable.collapse`, part 1), and a claim it decides is determined (`Certifiable.determined`). Where the split falls is the context type's setting, below. |
| Binding, the injectivity of the commitment | forced, for a preorder exactly where growth is antisymmetric; in general exactly where growth separates records by their neighbourhoods | `binding_iff_antisymm` and `binding_iff_nbhd_separates` (`Core.Parameters.Commitment`): records a commitment identifies have the same growth neighbourhoods (`ker_nbhd`), and the neighbourhood quotient is itself a commitment (`nbhdCommitment`); for a preorder, neighbourhood equivalence is mutual growth (`nbhdEq_iff_mutual`). Separation is strictly weaker than antisymmetry (`triadGrowth_not_antisymm`, `every_commitment_binds`). At the log, `prefix_commitment_binds` (`Core.Parameters.AtTheLog`). |
| The commitment function in general | forced up to what verification sees | Records it identifies have the same growth neighbourhoods (`ker_nbhd`); for a preorder, they grow into each other (`Commitment.ker'`). Monotone claims cannot tell such records apart. |
| What a domain records | absorbed | Every design is the bare record over its designed record (part 4, `Core.Owed.DesignReduction`). |
| The context type `X` | setting | What the verifier cannot see. Where it has one value, determination is vacuous (`subsingleton_context_trivializes`). |
| The growth relation | setting | Whether and how the record changes: any reflexive relation, transitive or not. |
| The stratum `S`, with its encodings | setting | What the verifier can compute; the oracle is its trivial value. |
| Reflexivity of growth | problem | Deciding a claim about the record covers the committed record itself. |
| Cohesion of the commitment function along the reach | grant | The first grant: records the commitment function identifies are joined by the closure of growth (`Cohesive`). It is necessary at the oracle (`oracle_cohesive_iff`) and binding at equality (`cohesive_discrete_iff_binding`). |
| The extension check | deployed instance | Read only by the deployed verifier, never by a verdict (`verifiable_iff_pullback`). An extension check exact for the growth exists exactly when the commitment function identifies only neighbourhood-equivalent records (`commitment_iff_ker_nbhd`), and it supplies the grant (`Commitment.cohesive`, `deployed_instance`). |
| Offline, deterministic, error-free acceptance, sound against every certificate | problem | That is what "an offline verifier decides" means (`Scheme`). |
| Injectivity of the commitment function on the equality lines (`hbind`) | grant | The first grant read at the discrete growth (`cohesive_discrete_iff_binding`). |
| Decided equality on commitments (`hEq`), on contexts (`hEqX`), on designed values | premise of admissibility 3 | The stratum compares the committed values a verifier reads (`Setting.Runs`): the commitment function's, the recorded one's from its two parts (`Stratum.Closed.dec_eq_prod`), the designed record's. |
| Certifiability closed under disjunction (`CertifiableOr`) | premise of admissibility 4 | Used only by the results about `∨` (`Profile.Holds.or`, `verifiable_positive_closure`). `Stratum` encodes pairs and not sums, so `Stratum.Closed` does not give it. |
| Transitivity of growth; down-linearity (`hlin`) | scope | Assumptions of the secondary results that use them (`binding_iff_antisymm`, `asOfAlong_monotone`, `divergence_monotone`); they restrict the growth setting, and the characterization uses neither. |
| Two distinct contexts (`hnt`), `[Nonempty Context]`, `[Denumerable Entry]`, `[Inhabited Entry]` | scope | Non-vacuity: the domain is rich enough to exhibit the existence results' witnesses. Over an empty context every claim is vacuously verifiable. |
| Append-only | not a component | Erasing nothing is forced only relative to a goal: every presence claim is enduring (`presence_endures_iff_erases_nothing`, `Core.Parameters.Erasure`). |

**The premises of admissibility.** The characterization's sufficiency at the
stratum (`characterization_cohesive`) uses three hypotheses that no theorem
forces, and they are named here once:

1. **`S.Closed`**: the verifier's power is closed under pairing,
   projection, composition and conjunction (`Stratum.Closed`);
2. **an admissible commitment function**: the commitment function is a map
   the stratum admits (`hC : S.Fn eR eC κ`);
3. **decided equality of committed values** (`hEq : S.Dec … (· = ·)`), and
   of contexts where they are recorded (`hEqX`).

The deployed verifier (`characterization`) decides an extension check in the
stratum (`hVC : S.Dec … Γ.VC`) in place of the third.

They are not further parameters. They restrict the stratum's admissible
values, as a complexity class's closure does, and say that the commitment
adds no power beyond the verifier's. At the identity commitment none is
needed (`writeOnce_iff`). Every later docstring that uses them refers back to
this paragraph. A fourth, closure of certifiability under disjunction
(`CertifiableOr`), is used only by the results about `∨`.

**Records of entries.** The statements that quantify over entries, presence,
what growth erases and the lift (`Core.Carrying.Image`), read records as
lists of entries (`Record`). Those are the places a general part reads the
record's shape, and they read only its entries.

**Necessity.** Each premise of the model is needed: dropping the context,
permanence or checkability lets a claim that owes trust read as verified,
shown at the computable stratum over the log (`Effective.Necessity`). Each
profile of the three conditions occurs, so the three vary independently
(`Effective.Profiles.cube_realized`).

The modules follow the table: `Core.Parameters.Commitment` for binding and
the commitment's kernel, then `Core.Parameters.Erasure` for the one row that
is not a component, and `Core.Parameters.AtTheLog` for the log.
-/
