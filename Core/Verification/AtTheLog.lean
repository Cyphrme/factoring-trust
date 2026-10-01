import Core.Verification.Characterization

/-!
# Part 1, at the log

The running example: records are finite lists of entries (`Record`), and a
log grows by appending, the prefix order `⊑` (`Ext`), proved reflexive,
transitive and antisymmetric directly rather than borrowed from a typeclass;
`prefixGrowth` is the log's `Growth`. The claims below are the examples part
1 reads its conditions against, each under the name the rest of the
development cites:

* `present`: the entry `e` is in the record — determined and monotone, so
  verifiable for good;
* `contextClaim`: the context is `ξ₁` — it reads the world, not the record,
  so it is not determined and owes a witness;
* `absenceClaim`: the entry `e` is not in the record — determined, and a
  safety claim, so not monotone: it owes a watcher;
* `isTip`: the record is exactly `w₀` — determined, and a co-safety claim
  (the record has passed through `w₀`) cut by a safety one (nothing more has
  come), so not monotone: currency owes a watcher;
* `happened p`: some prefix of the record satisfies `p` — the finitely
  witnessed half of liveness, monotone, so it owes no watcher.

The certifiability of these claims is the computable stratum's question, and
`stuckClaim`, which fails it, is defined there (`Effective.NonCertifiable`).

For a determined claim the module also gives its record-only projection
(`determinedProj`): determination is factoring through the record
(`determined_iff_factors`), and at the log monotonicity of a determined claim
is up-closure of its projection (`monotone_iff_projUpClosed`).
-/

namespace Factoring

variable {Entry Context : Type}

/-- Records over an entry alphabet `Entry`: finite lists of entries. How a
    record grows is a separate choice (`Growth`): by prefix (`prefixGrowth`),
    by inclusion (`inclGrowth`), or any other reflexive relation. (`|·|`, the
    length measure, is not modeled here; it is the effective stratum's
    proof-size bound, and this package does not encode complexity bounds.) -/
abbrev Record (Entry : Type) := List Entry

/-- A claim about a record of entries, in a context. -/
abbrev Claim (Entry Context : Type) := Record Entry → Context → Prop

/-! ## The prefix order -/

/-- Extension order `⊑` = prefix order (what a Merkle log realizes). -/
def Ext {Entry : Type} (w w' : Record Entry) : Prop := ∃ u : List Entry, w' = w ++ u

@[inherit_doc] scoped infix:50 " ⊑ " => Ext

/-- Every record extends itself. Proved by induction, so that nothing built on
    `prefixGrowth` acquires an axiom from it. -/
theorem ext_refl {Entry : Type} (w : Record Entry) : w ⊑ w :=
  ⟨[], by induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (a :: ·) ih⟩

theorem ext_trans {Entry : Type} {w w' w'' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w'') :
    w ⊑ w'' := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  exact ⟨u ++ u', by rw [hu', hu, List.append_assoc]⟩

/-- Prefix is antisymmetric. Proved by induction for the same reason as `ext_refl`:
    `prefix_commitment_binds` rests on it, so an axiom here would reach every theorem
    that uses binding. -/
theorem ext_antisymm {Entry : Type} {w w' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w) :
    w = w' := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨u', h⟩ := h2
  induction w with
  | nil =>
    cases u with
    | nil => rfl
    | cons _ _ => cases h
  | cons a w ih => exact congrArg (a :: ·) (ih (List.cons.inj h).2)

/-- The log's growth: records grow by appending, `⊑`. -/
def prefixGrowth (Entry : Type) : Growth (Record Entry) := ⟨Ext, ext_refl⟩

/-! ## Presence -/

/-- The claim that the entry `e` is present in the record. -/
def present (Context : Type) (e : Entry) : Claim Entry Context := fun w _ => e ∈ w

/-- A presence claim reads only the record. -/
theorem present_determined (e : Entry) : Determined (present Context e) :=
  fun _ _ _ => Iff.rfl

/-- Appending can only add entries, so a membership witness for `w`
    survives to any `w'` extending it: presence is monotone over prefix
    growth. -/
theorem present_monotone (e : Entry) :
    Monotone (prefixGrowth Entry) (present Context e) := by
  rintro w _ _ hmem ⟨u, rfl⟩
  exact List.mem_append_left u hmem

/-! ## The other running examples -/

/-- The context is `ξ₁`: a claim that reads the world and not the record. -/
def contextClaim (Entry : Type) (ξ₁ : Context) : Claim Entry Context := fun _ ξ => ξ = ξ₁

/-- With two contexts, some context claim is not determined: it owes a
    witness. -/
theorem contextClaim_not_determined (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, ¬ Determined (contextClaim Entry ξ₁) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  exact ⟨ξ₁, fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)⟩

/-- The entry `e` is absent from the record. `Entry` carries no assumed
    inhabitant, so every witness extending a record takes its entry as a
    parameter. -/
def absenceClaim (Context : Type) (e : Entry) : Claim Entry Context := fun w _ => e ∉ w

theorem absenceClaim_determined (e : Entry) : Determined (absenceClaim Context e) :=
  fun _ _ _ => Iff.rfl

/-- Absence is not monotone: `e` is absent from `[]`, and appending `e` makes
    it present. -/
theorem absenceClaim_not_monotone (e : Entry) (ξ : Context) :
    ¬ Monotone (prefixGrowth Entry) (absenceClaim Context e) := by
  intro hmono
  have h0 : absenceClaim Context e [] ξ := by simp [absenceClaim]
  have hext : ([] : Record Entry) ⊑ [e] := ⟨[e], by simp⟩
  exact (hmono [] [e] ξ h0 hext) (by simp)

/-- "The record is exactly `w₀`": currency, determined, and refuted by the very
    next append. -/
def isTip (w₀ : Record Entry) : Claim Entry Context := fun w _ => w = w₀

theorem isTip_determined (w₀ : Record Entry) : Determined (isTip (Context := Context) w₀) :=
  fun _ _ _ => Iff.rfl

/-- Currency is not monotone: `w₀ ⊑ w₀ ++ [e]`, but `isTip w₀` holds at `w₀`
    and fails at `w₀ ++ [e]`. -/
theorem isTip_not_monotone (w₀ : Record Entry) (e : Entry) (ξ : Context) :
    ¬ Monotone (prefixGrowth Entry) (isTip (Context := Context) w₀) := by
  intro hmono
  have h0 : isTip w₀ w₀ ξ := rfl
  have hext : w₀ ⊑ w₀ ++ [e] := ⟨[e], rfl⟩
  have heq : w₀ ++ [e] = w₀ := hmono w₀ (w₀ ++ [e]) ξ h0 hext
  have hlen : (w₀ ++ [e]).length = w₀.length := by rw [heq]
  simp at hlen

/-- "`p` has happened": some prefix of the record satisfies `p`. -/
def happened (p : Record Entry → Prop) : Claim Entry Context :=
  fun w _ => ∃ u, u ⊑ w ∧ p u

/-- **Liveness, finitely witnessed, is monotone.** Once some prefix satisfies
    `p`, every extension still has it as a prefix, so "`p` has happened" owes
    no watcher. Currency, "nothing more has come", is not (`isTip_not_monotone`). -/
theorem happened_monotone (p : Record Entry → Prop) :
    Monotone (prefixGrowth Entry) (happened (Context := Context) p) :=
  fun _ _ _ ⟨u, hu, hp⟩ hx => ⟨u, ext_trans hu hx, hp⟩

/-! ## The determined projection -/

section DeterminedProj

variable [Nonempty Context]

/-- The unique record-only projection `φ̂` of a determined claim (`[Nonempty Context]`
    licenses picking any witness context, via `Classical.ofNonempty`). -/
noncomputable def determinedProj (φ : Claim Entry Context) (_hd : Determined φ) :
    Record Entry → Prop :=
  fun w => φ w Classical.ofNonempty

theorem determinedProj_iff {φ : Claim Entry Context} (hd : Determined φ)
    (w : Record Entry) (ξ : Context) : determinedProj φ hd w ↔ φ w ξ :=
  hd w Classical.ofNonempty ξ

/-- For a determined `φ`, monotonicity lifts along `⊑` on the record-only projection
    `φ̂`. -/
theorem determinedProj_monotone {φ : Claim Entry Context} (hd : Determined φ)
    (hm : Monotone (prefixGrowth Entry) φ) (w w' : Record Entry) (h : determinedProj φ hd w)
    (hext : w ⊑ w') :
    determinedProj φ hd w' :=
  (determinedProj_iff hd w' Classical.ofNonempty).mpr
    (hm w w' Classical.ofNonempty ((determinedProj_iff hd w Classical.ofNonempty).mp h) hext)

/-- A determined claim equals its own record-only projection, restated as
    ambient-context-blind. The `Eq` (not just `Iff`) form `determined_iff_factors`
    packages existentially. -/
theorem determined_eq_proj {φ : Claim Entry Context} (hd : Determined φ) :
    φ = fun w _ => determinedProj φ hd w :=
  funext fun w => funext fun ξ => propext (determinedProj_iff hd w ξ).symm

/-- Determination, restated: `φ` is record-determined iff it factors through some
    record-only predicate `ψ`, i.e. is in the image of the pullback along
    `Record × Context → Record`. -/
theorem determined_iff_factors (φ : Claim Entry Context) :
    Determined φ ↔ ∃ ψ : Record Entry → Prop, φ = fun w _ => ψ w := by
  constructor
  · intro hd
    exact ⟨determinedProj φ hd, determined_eq_proj hd⟩
  · rintro ⟨ψ, rfl⟩
    exact fun _ _ _ => Iff.rfl

/-- Up-closure along `⊑`: the record-only analogue of `Monotone`. -/
def UpClosed (ψ : Record Entry → Prop) : Prop := ∀ w w', w ⊑ w' → ψ w → ψ w'

/-- For a determined `φ`, monotonicity is exactly up-closure of its projection.
    The forward direction is `determinedProj_monotone`; the reverse transports
    up-closure back across the projection at a fixed witness context. -/
theorem monotone_iff_projUpClosed {φ : Claim Entry Context} (hd : Determined φ) :
    Monotone (prefixGrowth Entry) φ ↔ UpClosed (determinedProj φ hd) := by
  constructor
  · intro hm w w' hext h
    exact determinedProj_monotone hd hm w w' h hext
  · intro hup w w' ξ hφ hext
    have h1 : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    exact (determinedProj_iff hd w' ξ).mp (hup w w' hext h1)

end DeterminedProj

end Factoring
