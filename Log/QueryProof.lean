import Core
import Log.Fold

/-!
# Log.QueryProof — the prefix-range fold

**Rank: structures (3), the log; a domain reading.** It reads the
characterization at the oracle (`endurance_construction`) and the growth
face at the log (`eon_trilemma_impossibility`), and contributes the
prefix-range query with its refutation and currency instances: key expiry
read as a claim of the model, positive where the query is monotone and
negative where it is not. Its schemes are generic, not succinct; the
succinct scheme is `Log.WindowScheme`'s.

The scheme side of the log, at its simplest: a list-homomorphic query
answered against the record's own commitment. The query is `Σ_μ [0, b)`: a
monoid-valued fold over the prefix `w.take b`, for an abstract measure
`μ : Entry → M`.

`queryClaim` admits an enduring-sound scheme immediately: it is `Determined`
and `Monotone`, so `endurance_construction` (`Log.ListModel`) hands one back
at the oracle stratum, and the constructed verifier is the demonstration.
Its certificate is the whole witnessing prefix, not succinct.

The bounded, succinct scheme for this same claim — a certificate of at most
`Nat.log2 b + 1` block summaries, each opened against the commitment through
an **abstract** opening relation `openBlock`, is the window scheme
(`Log.Window.windowScheme`) at the binary cover and
`a = 0`; it reaches every window `[a, b)`, not only `[0, b)`, and its prefix
bound is `Log.Window.prefixScheme_certLen`. The block arithmetic it is built
from (`Block`, `Decomposition`) lives in `Log.Window`, and the abstract
relation `BlockOpener`, with its external hypotheses
`OpeningSound`/`OpeningCompleteOn`, in `Log.WindowScheme`, whose
interface section explains the opening relation's rationale; those modules
are their only users. The fold monoid `FoldMonoid` and the list-homomorphic
fold `foldAll` are `Log.Fold`'s; this module supplies `queryClaim` itself,
and the refutation and tip instances.

The currency witness sits beside the query scheme rather than inside it:
`isTip` (`Core.Foundation.AtTheLog`) is the "currency" claim ("`w₀` is the
current tip") — `Determined` (a record either is `w₀` or it is not,
independent of context) but **not** `Monotone` (the very next append
refutes it), so `eon_trilemma_impossibility` forecloses any enduring-sound
scheme for it. With the moving window's absence of refutation
(`movingAbsence_not_monotone`) it is a negative result, stated to show the
positive one (the query scheme above) does not silently generalize past
where monotonicity holds.
-/

namespace Log.QueryProof

open Factoring

variable {Entry Context : Type}

variable {M : Type} (Γm : FoldMonoid M) (μ : Entry → M)

/-- The prefix-range query `Σ_μ [0, b)` — the object this instance exhibits a
    verification scheme for. -/
def prefixFold (w : Record Entry) (b : Nat) : M := foldAll Γm μ (w.take b)

/-! ## The claim -/

variable {V : Type} (finalize : M → V)

/-- The prefix-range query claim: the fold over `w`'s first `b` entries, finalized,
    equals `v` — and `b` is actually available (`b ≤ w.length`). Ignores `ξ`
    (`Determined`) by construction. -/
def queryClaim (Context : Type) (b : Nat) (v : V) : Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (prefixFold Γm μ w b) = v

theorem queryClaim_determined (b : Nat) (v : V) :
    Factoring.Determined (queryClaim Γm μ finalize Context b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'.take b = w.take b` for `b ≤ w.length` (appending
    never touches a committed prefix): the query's answer about a committed
    prefix survives every extension. -/
theorem queryClaim_monotone (b : Nat) (v : V) : Factoring.Monotone (prefixGrowth Entry) (queryClaim Γm μ finalize Context b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hble, heq⟩ := hφ
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have htake : prefixFold Γm μ (w ++ u) b = prefixFold Γm μ w b := by
    show foldAll Γm μ ((w ++ u).take b) = foldAll Γm μ (w.take b)
    rw [List.take_append_of_le_length hble]
  rw [htake]
  exact heq

/-! ## The scheme, obtained from the biconditional's converse

`queryClaim` is `Determined` and `Monotone`; `endurance_construction`
(`Log.ListModel`, the characterization's ⟸ direction at the log) therefore
hands back an enduring-sound scheme with no further work — the constructed
verifier IS the demonstration. Its certificate is the generic one
(`Record × Unit × Γ.VCProof`, over the checker
`Factoring.oracle_certifiable_iff` supplies at the oracle), i.e. the whole
witnessing prefix: the converse proves existence, not succinctness, which is
exactly why the concrete, bounded scheme is exhibited separately
(`Log.Window.windowScheme`). -/

theorem queryClaim_enduring_exists {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (b : Nat) (v : V) :
    Verifiable oracle () Γ.C (prefixGrowth _).grow (queryClaim Γm μ finalize Context b v) :=
  endurance_construction Γ (queryClaim Γm μ finalize Context b v)
    (queryClaim_determined Γm μ finalize b v)
    (queryClaim_monotone Γm μ finalize b v)

/-! ## Provable absence of refutation, as a query proof

The claim "I hold every refutation of c":
a verifier can prove to itself, from a bounded prefix alone, that every entry bearing
on `c` up to that point is already in hand. The measure is parametric in an abstract
`refutes : Entry → Bool`; this file does not model what refutation of a claim means,
only that whether a given entry constitutes one is decidable per-entry — the semantics
of `refutes` is the domain's business, kept out of this module exactly as
`openBlock`'s soundness is kept external (`Log.Window.OpeningSound`)
rather than baked into `Log.Window.BlockOpener`. -/

/-- The refutation measure: an entry contributes itself when it refutes the claim under
    audit, nothing otherwise. Parametric in `refutes` — the abstract predicate is the
    whole interface; what makes an entry a refutation is the follow-up paper's
    business, not this one's. -/
def refuteMeasure (refutes : Entry → Bool) (e : Entry) : List Entry :=
  if refutes e then [e] else []

/-- **Absence of refutation, fixed window**: "no entry in `[0, b)` refutes c," as
    a `queryClaim` instance — the fold accumulates every refuting entry seen so
    far, finalized by `List.isEmpty`. -/
def refutationAbsenceClaim (refutes : Entry → Bool) (b : Nat) : Claim Entry Context :=
  queryClaim (listMonoid Entry) (refuteMeasure refutes) List.isEmpty Context b true

/-- The enduring scheme, at the oracle stratum, exactly as `queryClaim_enduring_exists`
    hands it to every instance of the query class. -/
theorem refutationAbsence_enduring_exists [Nonempty Context] (refutes : Entry → Bool)
    {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (b : Nat) :
    Verifiable oracle () Γ.C (prefixGrowth _).grow (refutationAbsenceClaim (Context := Context) refutes b) :=
  queryClaim_enduring_exists (listMonoid Entry) (refuteMeasure refutes) List.isEmpty Γ b true

/-! The bound on the number of block **openings** this instance's certificates carry
(`Log.Window.refutationAbsence_certLen`) is the window scheme's prefix bound
at this instance, stated with the scheme in `Log.WindowScheme`.

## The contrast — the same measure over the moving window

The single parameter that makes query proofs load-bearing: swap the fixed window for
the current record and the very same measure is no longer `Monotone` — the next
refuting entry flips the answer. Absence over `[0, b)` is verifiable and endures;
absence over `[0, now)` does not. -/

/-- **Absence of refutation, moving window**: "no entry anywhere in the record
    refutes c" — the same measure, folded over the whole record rather than a
    fixed prefix. -/
def movingAbsenceClaim (refutes : Entry → Bool) : Claim Entry Context :=
  fun w _ => foldAll (listMonoid Entry) (refuteMeasure refutes) w = []

/-- **The contrast itself**: not `Monotone` — appending a single refuting entry `e`
    flips the claim from holding (at `[]`) to failing (at `[e]`). Parametric in the
    witnessing entry `e`, in the idiom `isTip_not_monotone` uses: no `Entry`
    inhabitant may be assumed. -/
theorem movingAbsence_not_monotone (refutes : Entry → Bool) (e : Entry)
    (he : refutes e = true) [Nonempty Context] :
    ¬ Factoring.Monotone (prefixGrowth Entry) (movingAbsenceClaim (Context := Context) refutes) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  have h0 : movingAbsenceClaim refutes [] ξ := by
    show foldAll (listMonoid Entry) (refuteMeasure refutes) [] = []
    rfl
  have hext : ([] : Record Entry) ⊑ [e] := ⟨[e], rfl⟩
  have hfail : movingAbsenceClaim refutes [e] ξ := hmono [] [e] ξ h0 hext
  have hcompute : foldAll (listMonoid Entry) (refuteMeasure refutes) [e] = refuteMeasure refutes e := by
    show ([e] : Record Entry).foldl
        (fun acc x => (listMonoid Entry).op acc (refuteMeasure refutes x)) (listMonoid Entry).e
      = refuteMeasure refutes e
    simp [listMonoid]
  have hfail' : foldAll (listMonoid Entry) (refuteMeasure refutes) [e] = [] := hfail
  rw [hcompute] at hfail'
  simp [refuteMeasure, he] at hfail'

/-! ## The currency witness, beside the query scheme

`isTip w₀`, a running example of the foundation
(`Core.Foundation.AtTheLog`), is `queryClaim`'s dual: "no proof of
currency," stated in this model's own `Claim` type. -/

/-- The connection to the endurance biconditional: `isTip` admits no enduring-sound
    scheme at any commitment, at the oracle stratum — `eon_trilemma_impossibility`
    applied, the query scheme's positive result mirrored by its negative complement. -/
theorem isTip_no_enduring_scheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (w₀ : Record Entry)
    (e : Entry) [Nonempty Context] :
    ¬ Verifiable oracle () Γ.C (prefixGrowth _).grow (isTip (Context := Context) w₀) :=
  eon_trilemma_impossibility Γ (isTip w₀) (isTip_not_monotone w₀ e)

end Log.QueryProof
