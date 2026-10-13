/-!
# Evidence — Distinct: counting parts rather than paths

**Rank: structures (3), the evidence record.** A counting lemma, with no
theory of its own: it reads only lists, and contributes the distinct count
`card` that `Evidence.Accounting` and `Evidence.Partition` use for sizes, so
that a part two roots or two build paths share counts once.

`depclosure` is the tree unfolding of a node, so a part shared along two
build paths appears in it once per path, as a part two roots share appears
once per root in `parts`; every list the accounting filters from them
inherits the repetition. The accounting's counts — the
surface's size, the three parts' sizes, the distance — are about *parts*,
so they are taken over distinct members: `card l` is the number of distinct
elements of `l`, with a part identified by its whole `Node` value (see
`Evidence.Node`, "Node identity"). The lists themselves are untouched, so
every membership-level law (cover, disjointness, the marks, `StandsOnSeeds`,
`ProvenanceThreshold`) stands as it was; only statements about sizes move to
`card`.

Mathlib-free, like the rest of `Evidence`: `nub` is the order-preserving
deduplication (keep the last occurrence), and the few facts the counts
need about it are proved here.
-/

namespace Evidence

variable {α : Type} [DecidableEq α]

/-- Order-preserving deduplication: each element is kept at its last
    occurrence. -/
def nub : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then nub xs else x :: nub xs

/-- **`card l`**: the number of distinct elements of `l`. -/
def card (l : List α) : Nat := (nub l).length

theorem mem_nub {x : α} : ∀ {l : List α}, x ∈ nub l ↔ x ∈ l
  | [] => by simp [nub]
  | y :: ys => by
      by_cases hy : y ∈ ys
      · simp only [nub, hy, if_true, List.mem_cons]
        rw [mem_nub]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact hy
          · exact h
      · simp only [nub, hy, if_false, List.mem_cons]
        rw [mem_nub]

theorem nodup_nub : ∀ (l : List α), (nub l).Nodup
  | [] => by simp [nub]
  | y :: ys => by
      by_cases hy : y ∈ ys
      · simp only [nub, hy, if_true]
        exact nodup_nub ys
      · simp only [nub, hy, if_false]
        exact List.nodup_cons.mpr ⟨fun h => hy (mem_nub.mp h), nodup_nub ys⟩

/-- Deduplication commutes with filtering: a filter keeps or drops every
    occurrence of an element together, so which occurrence survives the
    deduplication does not change which elements pass. -/
theorem nub_filter (p : α → Bool) (l : List α) : nub (l.filter p) = (nub l).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x = true
    · by_cases hx : x ∈ xs
      · have : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, hp⟩
        simp [hp, nub, hx, this, ih]
      · have : x ∉ xs.filter p := fun h => hx (List.mem_filter.mp h).1
        simp [hp, nub, hx, this, ih]
    · by_cases hx : x ∈ xs
      · simp [hp, nub, hx, ih]
      · simp [hp, nub, hx, ih]

/-- A duplicate-free list inside another is no longer than it. -/
theorem nodup_length_le_of_subset : ∀ {a b : List α}, a.Nodup → a ⊆ b → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: a, b, hn, hs => by
      have hx : x ∈ b := hs List.mem_cons_self
      have hxa : x ∉ a := (List.nodup_cons.mp hn).1
      have ha : a.Nodup := (List.nodup_cons.mp hn).2
      have hsub : a ⊆ b.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun (h : y = x) => hxa (h ▸ hy))).mpr (hs (List.mem_cons_of_mem x hy))
      have := nodup_length_le_of_subset ha hsub
      rw [List.length_erase_of_mem hx] at this
      have hpos : 0 < b.length := List.length_pos_of_mem hx
      simp only [List.length_cons]; omega

/-- `card` is monotone in membership: fewer distinct members, never more. -/
theorem card_le_of_subset {l₁ l₂ : List α} (h : l₁ ⊆ l₂) : card l₁ ≤ card l₂ :=
  nodup_length_le_of_subset (nodup_nub l₁) (fun _ hx => mem_nub.mpr (h (mem_nub.mp hx)))

/-- The distinct count is zero exactly on the empty list. -/
theorem card_eq_zero_iff {l : List α} : card l = 0 ↔ l = [] := by
  rw [card, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun _ => not_congr mem_nub

end Evidence
