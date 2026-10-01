import Core.Verification.Characterization

/-!
# Part 2: why is the model what it is?

Part 1 stated the problem by a record, a context, a way the record grows, a
commitment to that growth, and a verifier's power. This part shows that the
model has no other free choice: every component is forced by a theorem,
absorbed into another, one of three free settings, a clause of stating the
problem, or one of three regularity hypotheses. The table classes each
component and names what classes it.

| Component | Kind | Why |
|:--|:--|:--|
| The claim `φ : R → X → Prop` | input | Arbitrary. |
| The split into the record and the context | forced | The record is what the verifier holds; a claim it decides is determined (`Certifiable.determined`, `Verifiable.collapse`, part 1). |
| Binding, the injectivity of the commitment | forced exactly where growth is antisymmetric, for a preorder | `binding_iff_antisymm` (`Core.Parameters.Commitment`): records a commitment identifies grow into each other (`Commitment.ker'`); for a preorder, the commitment is the record up to mutual growth, and that quotient is itself a commitment (`quotientCommitment`); outside preorders binding can hold without antisymmetry (`every_commitment_binds`). At the log, `prefix_commitment_binds` (`Core.Parameters.AtTheLog`). |
| The commitment function in general | forced up to what verification sees | Records it identifies have the same growth neighbourhoods (`ker_nbhd`); for a preorder, they grow into each other (`Commitment.ker'`). Monotone claims cannot tell such records apart. |
| What a domain records | absorbed | Every design is the bare record over its designed record (part 4, `Core.Owed.DesignReduction`). |
| The context type `X` | setting | What the verifier cannot see. Where it has one value, determination is vacuous (`subsingleton_context_trivializes`). |
| The growth relation | setting | Whether and how the record changes: any reflexive relation, transitive or not. |
| The stratum `S`, with its encodings | setting | What the verifier can compute; the oracle is its trivial value. |
| Reflexivity of growth | problem | Deciding a claim about the record covers the committed record itself. |
| The extension check's soundness and completeness | problem | That is what a commitment to growth is (`Commitment`). |
| Offline, deterministic, error-free acceptance, sound against every certificate | problem | That is what "an offline verifier decides" means (`Scheme`). |
| Append-only | not a component | Erasing nothing is forced only relative to a goal: every presence claim verifiable for good (`presence_endures_iff_erases_nothing`, `Core.Parameters.Erasure`). |

**The three regularity hypotheses.** The characterization's sufficiency uses
three hypotheses that no theorem forces, and they are named here once:

1. **`S.Closed`**: the verifier's power is closed under pairing,
   projection, composition and conjunction (`Stratum.Closed`);
2. **an admissible commitment function**: the commitment is a map the
   stratum admits (`hC : S.Fn eR eC Γ.C`);
3. **an extension check decided in the stratum**
   (`hVC : S.Dec … Γ.VC`).

They are not further parameters. They restrict the stratum's admissible
values, as a complexity class's closure does, and say that the commitment
adds no power beyond the verifier's. At the identity commitment none is
needed (`writeOnce_iff`). Every later docstring that uses them refers back to
this paragraph.

**Records of entries.** The statements that quantify over entries, presence
and what growth erases, read records as lists of entries (`Record`). That is
the one place a general part reads the record's shape, and it reads only its
entries.

**Necessity.** That each condition is live, that dropping one lets a claim
that owes trust read as verified, is shown at the computable stratum over the
log (`Effective.Necessity`); the cube of profiles that supersedes it comes
with the computable stratum's profiles.

The modules follow the table: `Core.Parameters.Commitment` for binding and
the commitment's kernel, then `Core.Parameters.Erasure` for the one row that
is not a component, and `Core.Parameters.AtTheLog` for the log.
-/
