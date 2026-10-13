import Core.Foundation.Characterization

/-!
# Core.Foundation.AtTheLog — the foundation at the log

**Rank: the foundation (0).** It reads the model (`Core.Foundation.Model`)
and contributes the running example every later rank is read against: the
log, a record of entries (`Record`) that grows by appending, the prefix
order `⊑` (`Ext`), proved reflexive, transitive and antisymmetric directly
rather than borrowed from a typeclass; `prefixGrowth` is the log's
`Growth`. The claims below are the examples the three conditions are read
against, each under the name the rest of the development cites:

* `present` (`Core.Foundation.Model`): the entry `e` is in the record —
  determined, and monotone at the log, so an enduring claim;
* `contextClaim`: the context is `ξ₁` — it reads the world, not the record,
  so it is not determined and owes a witness;
* `absenceClaim`: the entry `e` is not in the record — determined, and a
  safety claim, so not monotone: it owes a watcher;
* `isTip`: the record is exactly `w₀` — determined (`isTip_determined`), and
  a co-safety claim (the record has passed through `w₀`) cut by a safety one
  (nothing more has come), so not monotone (`isTip_not_monotone`): currency
  owes a watcher;
* `happened p`: some prefix of the record satisfies `p` — the finitely
  witnessed half of liveness, monotone (`happened_monotone`), so it owes no
  watcher.

The certifiability of these claims is the computable stratum's question, and
`stuckClaim` and `unsettledClaim`, which fail it, are defined there
(`Effective.NonCertifiable`). Growth that overwrites, under which presence
claims stop enduring, belongs to the given
(`overwrite_presence_not_verifiable`, `Core.Given.Erasure`).
-/

namespace Factoring

variable {Entry Context : Type}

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
theorem absenceClaim_not_monotone (e : Entry) [Nonempty Context] :
    ¬ Monotone (prefixGrowth Entry) (absenceClaim Context e) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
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
theorem isTip_not_monotone (w₀ : Record Entry) (e : Entry) [Nonempty Context] :
    ¬ Monotone (prefixGrowth Entry) (isTip (Context := Context) w₀) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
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

end Factoring

/-! ## An instance

A presence claim at a concrete entry has the two conditions of the
verifiable profile that need no checker. -/

/-- The claim that `3` is in the log is determined and monotone. -/
example : Factoring.Determined (Factoring.present (Entry := Nat) Bool 3) ∧
    Factoring.Monotone (Factoring.prefixGrowth Nat) (Factoring.present (Entry := Nat) Bool 3) :=
  ⟨Factoring.present_determined 3, Factoring.present_monotone 3⟩
