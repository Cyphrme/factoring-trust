import Core.Foundation.AtTheLog
import Core.Given.AtTheLog

/-!
# Log.Width — opening certificates, and the width of a claim

**Rank: structures (3), the log; the certificate side.** It reads the
model's schemes and enduring soundness and, from the given, the prefix
growth (`Core.Given.AtTheLog`). It contributes a second construction for
small certificates, independent theorems on the second measure: the normal
form of a claim of width `k` (`width_iff`), the point-opening scheme and its
cost.

A second way to certify a claim about the record, beside folding a window:
open a few positions and check what they hold. An atom is "position `i` holds
`e`" (`Atoms`, `Sat`). A claim has `k`-opening certificates when every record
satisfying it satisfies some set of at most `k` atoms that forces the claim on
every record satisfying them (`HasOpenings`).

## Width is the normal form's

`width_iff`: a claim has `k`-opening certificates exactly when it is a union
of cylinders, each pinned at at most `k` positions (`WidthDNF`) — the
claim's 1-certificate complexity over these atoms. Pinned positions
stay pinned as the record grows, so a claim of finite width is monotone
(`widthDNF_monotone`).

## The point-opening scheme

Over an opener of single positions, sound and complete against the commitment
(`PointOpener`, `PointSound`, `PointComplete`), a claim of width `k` has a
scheme whose certificate is one of its normal form's atom sets, each atom
opened (`pointScheme`). It is enduring-sound (`pointScheme_enduringSound`),
and an accepted certificate opens at most `k` positions
(`pointScheme_count`) and, for entries of size at most `B`, at most `k * B`
worth of entries (`pointScheme_cost`): both bounds are constant in the
window. What one opening costs is the opener's, abstract here as in
`Log.WindowScheme`.

## Folds and widths overlap; neither contains the other

"Two entries of `[0, b)` are equal" has width 2 (`twoPointEq_width`). It is
a fold only over a summary as large as the window (every fixed-window
predicate is, `Log.WindowScheme`), and not a eusynoptic one: a fold summary
that decides it on a window of width `2n` takes `2^n` values on `[0, n)`, by
the fooling-set bound for disjointness (Arora and Barak, *Computational
Complexity*, 2009, ch. 13). In the other direction, the count over `[0, b)`
is a eusynoptic fold of width `b`: any proper set of pinned positions leaves
the count free. Neither of these two facts is mechanized. So the claims
with small certificates form a genus with two known constructions that
overlap: folds over indexed entries (`Log.Indexed`), with folds over raw
entries as their index-blind case, and bounded-width certificates (this
module).
-/

namespace Log.Width

open Factoring

variable {Entry Context : Type}

/-! ## Atoms and width -/

/-- A set of atoms: positions with the entries they must hold. -/
abbrev Atoms (Entry : Type) := List (Nat × Entry)

/-- The record holds every atom of `A`. -/
def Sat (A : Atoms Entry) (w : Record Entry) : Prop := ∀ p ∈ A, w[p.1]? = some p.2

/-- A position the record holds, a longer record holds too. -/
theorem sat_monotone {A : Atoms Entry} {w w' : Record Entry} (h : Sat A w) (hx : w ⊑ w') :
    Sat A w' := by
  obtain ⟨u, rfl⟩ := hx
  intro p hp
  have hw := h p hp
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hw
  rw [List.getElem?_append_left hi]
  exact hw

/-- `φ` has `k`-opening certificates: every record satisfying it holds some
    set of at most `k` atoms that forces it. -/
def HasOpenings (k : Nat) (φ : Record Entry → Prop) : Prop :=
  ∀ w, φ w → ∃ A : Atoms Entry, A.length ≤ k ∧ Sat A w ∧ ∀ w', Sat A w' → φ w'

/-- `φ` is a union of cylinders, each pinned at at most `k` positions. -/
def WidthDNF (k : Nat) (φ : Record Entry → Prop) : Prop :=
  ∃ F : Atoms Entry → Prop, (∀ A, F A → A.length ≤ k) ∧ ∀ w, φ w ↔ ∃ A, F A ∧ Sat A w

/-- **Opening certificates are the width.** Forward, the forcing atom sets of
    at most `k` atoms are the normal form's cylinders; backward, the cylinder
    a record lies in is its certificate. -/
theorem width_iff (k : Nat) (φ : Record Entry → Prop) : HasOpenings k φ ↔ WidthDNF k φ := by
  constructor
  · intro h
    refine ⟨fun A => A.length ≤ k ∧ ∀ w', Sat A w' → φ w', fun A hA => hA.1, fun w => ?_⟩
    exact ⟨fun hw => let ⟨A, hl, hs, hf⟩ := h w hw; ⟨A, ⟨hl, hf⟩, hs⟩,
      fun ⟨A, ⟨_, hf⟩, hs⟩ => hf w hs⟩
  · rintro ⟨F, hF, hφ⟩ w hw
    obtain ⟨A, hA, hs⟩ := (hφ w).mp hw
    exact ⟨A, hF A hA, hs, fun w' hs' => (hφ w').mpr ⟨A, hA, hs'⟩⟩

/-- A claim of finite width is monotone at the log. -/
theorem widthDNF_monotone {k : Nat} {φ : Record Entry → Prop} (h : WidthDNF k φ) :
    Monotone (prefixGrowth Entry) (fun w (_ : Context) => φ w) := by
  obtain ⟨F, -, hφ⟩ := h
  intro w w' _ hw hx
  obtain ⟨A, hA, hs⟩ := (hφ w).mp hw
  exact (hφ w').mpr ⟨A, hA, sat_monotone hs hx⟩

/-! ## The point-opening scheme -/

/-- An opener of single positions against a committed value. -/
structure PointOpener (Comm Entry : Type) where
  /-- The opening of position `i` to `e` is accepted at a committed value. -/
  openAt : Comm → Nat → Entry → Prop

variable {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (Op : PointOpener Comm Entry)

/-- An accepted opening tells the truth about the committed record. -/
def PointSound : Prop := ∀ w i e, Op.openAt (Γ.C w) i e → w[i]? = some e

/-- Every position the committed record holds has an accepted opening. -/
def PointComplete : Prop := ∀ w i e, w[i]? = some e → Op.openAt (Γ.C w) i e

/-- **The honest point opener**, the interface's example: it accepts opening
    position `i` to `e` exactly when some record committing to the given
    value holds `e` there. -/
def honestPointOpener : PointOpener Comm Entry where
  openAt h i e := ∃ w : Record Entry, Γ.C w = h ∧ w[i]? = some e

/-- **The honest point opener is sound**, a realization of `PointSound`: a
    record committing to the given value is the committed record, because the
    commitment function binds at the log (`prefix_commitment_binds`), so an
    accepted opening tells the truth about it. -/
theorem honestPointOpener_sound : PointSound Γ (honestPointOpener Γ) := by
  rintro w i e ⟨w', hC, he⟩
  obtain rfl := prefix_commitment_binds Γ w' w hC
  exact he

/-- The honest point opener is complete on every position. -/
theorem honestPointOpener_complete : PointComplete Γ (honestPointOpener Γ) :=
  fun w _ _ he => ⟨w, rfl, he⟩

/-- The point-opening scheme for a claim in normal form `F`: the certificate
    is an atom set of `F`, each atom opened. -/
def pointScheme (hc : PointComplete Γ Op) (F : Atoms Entry → Prop) (φ : Claim Entry Context)
    (hφ : ∀ w ξ, φ w ξ ↔ ∃ A, F A ∧ Sat A w) : Scheme oracle () Γ.C φ where
  Proof := Atoms Entry
  eP := ()
  V h A := F A ∧ ∀ p ∈ A, Op.openAt h p.1 p.2
  dec := trivial
  complete w ξ h := by
    obtain ⟨A, hA, hs⟩ := (hφ w ξ).mp h
    exact ⟨A, hA, fun p hp => hc _ _ _ (hs p hp)⟩

/-- **The point-opening scheme is enduring-sound**: the opened atoms hold of
    the committed record, so of every record it grows into. -/
theorem pointScheme_enduringSound (hc : PointComplete Γ Op) (hs : PointSound Γ Op)
    (F : Atoms Entry → Prop) (φ : Claim Entry Context) (hφ : ∀ w ξ, φ w ξ ↔ ∃ A, F A ∧ Sat A w) :
    EnduringSound (prefixGrowth Entry) (pointScheme Γ Op hc F φ hφ) :=
  fun _ A ⟨hA, ho⟩ w' ξ hx => (hφ w' ξ).mpr ⟨A, hA, sat_monotone (fun p hp => hs _ _ _ (ho p hp)) hx⟩

/-- **Opening count.** An accepted certificate opens at most `k` positions. -/
theorem pointScheme_count (hc : PointComplete Γ Op) {k : Nat} (F : Atoms Entry → Prop)
    (hF : ∀ A, F A → A.length ≤ k) (φ : Claim Entry Context)
    (hφ : ∀ w ξ, φ w ξ ↔ ∃ A, F A ∧ Sat A w) (h : Comm) (A : Atoms Entry)
    (hv : (pointScheme Γ Op hc F φ hφ).V h A) : A.length ≤ k :=
  hF A hv.1

private theorem sum_size_le {B : Nat} (size : Entry → Nat) (hB : ∀ e, size e ≤ B) :
    ∀ A : Atoms Entry, (A.map (fun p => size p.2)).sum ≤ A.length * B
  | [] => by simp
  | p :: ps => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := sum_size_le size hB ps
      have h2 := hB p.2
      omega

/-- **Opening cost.** With entries of size at most `B`, an accepted
    certificate opens at most `k * B` worth of entries, whatever the window. -/
theorem pointScheme_cost (hc : PointComplete Γ Op) {k B : Nat} (size : Entry → Nat)
    (hB : ∀ e, size e ≤ B) (F : Atoms Entry → Prop) (hF : ∀ A, F A → A.length ≤ k)
    (φ : Claim Entry Context) (hφ : ∀ w ξ, φ w ξ ↔ ∃ A, F A ∧ Sat A w) (h : Comm)
    (A : Atoms Entry) (hv : (pointScheme Γ Op hc F φ hφ).V h A) :
    (A.map (fun p => size p.2)).sum ≤ k * B :=
  Nat.le_trans (sum_size_le size hB A) (Nat.mul_le_mul_right B (hF A hv.1))

/-! ## Two-point equality has width 2 -/

/-- Two entries of `[0, b)` are equal. -/
def twoPointEq (b : Nat) : Record Entry → Prop :=
  fun w => ∃ i j e, i < j ∧ j < b ∧ w[i]? = some e ∧ w[j]? = some e

/-- **Two-point equality has width 2**: its cylinders pin the two equal
    positions. -/
theorem twoPointEq_width (b : Nat) : WidthDNF 2 (twoPointEq (Entry := Entry) b) := by
  refine ⟨fun A => ∃ i j e, i < j ∧ j < b ∧ A = [(i, e), (j, e)], ?_, fun w => ?_⟩
  · rintro A ⟨i, j, e, -, -, rfl⟩; simp
  · constructor
    · rintro ⟨i, j, e, hij, hjb, hi, hj⟩
      refine ⟨[(i, e), (j, e)], ⟨i, j, e, hij, hjb, rfl⟩, ?_⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hi
      · exact hj
    · rintro ⟨A, ⟨i, j, e, hij, hjb, rfl⟩, hs⟩
      exact ⟨i, j, e, hij, hjb, hs (i, e) (by simp), hs (j, e) (by simp)⟩

end Log.Width
