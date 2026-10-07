import Log.PositionalWindow

set_option autoImplicit false

/-!
# Log.BoundaryIff — the boundary, as a characterization

`Log.PositionalBoundary.representation` reads a sound, complete,
non-over-revealing window scheme into a finalized local positional
homomorphism: the boundary stated as a bound. This module states it the
other way too, so that it reads as the characterization the rest of the
development is shaped around: a window query has such a scheme **exactly
when** its answers compose — equal answers on `[a, b)` and on `[b, c)` give
equal answers on `[a, c)` (`AnswersCompose`, `boundary_iff`). Necessity holds
for *any* positional scheme (`necessity`), so no scheme a wider positional
language could offer reaches past it; sufficiency builds one scheme that
does, over a flat monoid — the answers' own syntactic quotient, consolidated
with a unit and a zero and lifted at each entry's index, opened by the
honest opener and covered by the binary cover (`sufficiency`). The boundary
is **the limit of recombining certificates**: nothing a scheme built this
way could check that composing answers does not already settle, and nothing
composing answers settles that such a scheme could not be built to check.

Two further facts sharpen what the iff says. First, composing answers is
exactly the answers being their own syntactic congruence
(`answersCompose_iff_syntactic`): two segments of the same length are
interchangeable in every surrounding context exactly when they give the same
answer, which is Myhill–Nerode for window queries, read at this domain
(credit: Myhill–Nerode, the classical theorem relating a language's residual
classes to its minimal recognizer). The consolidated monoid built for
sufficiency computes the fold of a list by splitting it anywhere and
combining the two halves' folds (`fold_eq`, via `segOp`/`clOp`), which is
Gibbons's third homomorphism lemma for this domain (credit: Gibbons, *The
Third Homomorphism Theorem*): a function is a list homomorphism, computable
by splitting the input anywhere, exactly when it is both a left fold and a
right fold, and `AnswersCompose` is what supplies the splitting-anywhere
associativity this construction needs.

Succinct arguments — a scheme whose acceptance is checked against a root
rather than by recombining opened summaries through a monoid — and
streaming interactive proofs lie outside what this module characterizes:
`boundary_iff`'s scheme shape is `Log.PositionalBoundary`'s `Sound`, which
factors acceptance through a positional monoid's own `op`/`e`, definitionally,
not as a hypothesis on an arbitrary verifier; a scheme whose acceptance has
another shape is simply not a value of the existential the iff quantifies
over.
-/

namespace Log
namespace BoundaryIff

open Factoring Log.Positional Log.PositionalBoundary Log.PositionalWindow Log.Window

variable {Entry Val : Type}

/-- A window query. -/
abbrev WQ (Entry Val : Type) :=
  (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val

/-- **The answers compose**: equal answers on `[a, b)` and on `[b, c)` give
    equal answers on `[a, c)`. -/
def AnswersCompose (q : WQ Entry Val) : Prop :=
  ∀ (a b c : Nat) (w w' : Record Entry) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.length) (hc' : c ≤ w'.length),
    q a b w hab (Nat.le_trans hbc hc) = q a b w' hab (Nat.le_trans hbc hc') →
    q b c w hbc hc = q b c w' hbc hc' →
    q a c w (Nat.le_trans hab hbc) hc = q a c w' (Nat.le_trans hab hbc) hc'

/-! ## Necessity, at any positional scheme -/

/-- **Necessity.** Any positional scheme — any positional monoid, any
    opener — whose query is local, sound, complete and non-over-revealing
    has composing answers: positions buy nothing the composition law does
    not already grant. -/
theorem necessity {Comm : Type} {M : Nat → Nat → Type} (Γm : PositionalMonoid M)
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val) (q : WQ Entry Val)
    (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hnor : NonOverRevealing Γm Γ Op finalize) :
    AnswersCompose q := by
  intro a b c w w' hab hbc hc hc' h1 h2
  have hH := h_isLocalHom Γm Γ Op finalize q hloc hsound hcomp hnor
  have e1 := hnor a b _ _
    (h_realized Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
    (h_realized Γm Γ Op finalize q hcomp a b w' hab (Nat.le_trans hbc hc'))
    ((h_finalize Γm Γ Op finalize q hcomp a b w hab _).trans
      (h1.trans (h_finalize Γm Γ Op finalize q hcomp a b w' hab _).symm))
  have e2 := hnor b c _ _
    (h_realized Γm Γ Op finalize q hcomp b c w hbc hc)
    (h_realized Γm Γ Op finalize q hcomp b c w' hbc hc')
    ((h_finalize Γm Γ Op finalize q hcomp b c w hbc hc).trans
      (h2.trans (h_finalize Γm Γ Op finalize q hcomp b c w' hbc hc').symm))
  have hm : h Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc
      = h Γm Γ Op finalize q hcomp a c w' (Nat.le_trans hab hbc) hc' := by
    rw [hH.split a b c w hab hbc hc, hH.split a b c w' hab hbc hc', e1, e2]
  exact (h_finalize Γm Γ Op finalize q hcomp a c w _ hc).symm.trans
    ((congrArg (@finalize a c) hm).trans (h_finalize Γm Γ Op finalize q hcomp a c w' _ hc'))

/-! ## Answers on segments -/

section Segments

variable [Inhabited Entry] (q : WQ Entry Val)

/-- The answer on a segment `s` starting at index `a`, read as the query's
    answer against a record padded on the left so `s` lands at `[a, a +
    s.length)`. -/
def ans (a : Nat) (s : List Entry) : Val :=
  q a (a + s.length) (List.replicate a default ++ s) (Nat.le_add_right _ _) (by simp)

omit [Inhabited Entry] in
theorem q_congr_b {a b b' : Nat} (h : b = b') (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length)
    (hab' : a ≤ b') (hb' : b' ≤ w.length) : q a b w hab hb = q a b' w hab' hb' := by
  subst h; rfl

theorem slice_pad (a : Nat) (s : List Entry) :
    slice (List.replicate a default ++ s) a (a + s.length) = s := by
  simp [slice, List.take_append]

omit [Inhabited Entry] in
theorem length_slice (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    (slice w a b).length = b - a := by
  simp [slice, List.length_drop, List.length_take]; omega

variable {q}

/-- A local query's answer on `[a, b)` is `ans` of the slice it reads. -/
theorem q_eq_ans (hloc : QueryLocal q) (w : Record Entry) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ w.length) : q a b w hab hb = ans q a (slice w a b) := by
  have hl := length_slice w hab hb
  have hb2 : a + (slice w a b).length = b := by omega
  unfold ans
  rw [q_congr_b q hb2.symm w hab hb (Nat.le_add_right _ _) (by omega)]
  apply hloc
  rw [slice_pad, hb2]

/-- Segments of one answer at one start and length. -/
def segRel (q : WQ Entry Val) (x y : Nat × List Entry) : Prop :=
  x.1 = y.1 ∧ x.2.length = y.2.length ∧ ans q x.1 x.2 = ans q y.1 y.2

/-- The syntactic quotient of segments: same start, same length, same
    answer. -/
def segSetoid (q : WQ Entry Val) : Setoid (Nat × List Entry) where
  r := segRel q
  iseqv := ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ => ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩⟩

omit [Inhabited Entry] in
theorem slice_three (u s t : List Entry) :
    slice (u ++ s ++ t) u.length (u.length + s.length) = s ∧
    slice (u ++ s ++ t) (u.length + s.length) (u.length + s.length + t.length) = t ∧
    slice (u ++ s ++ t) u.length (u.length + s.length + t.length) = s ++ t := by
  refine ⟨?_, ?_, ?_⟩
  · simp [slice, List.take_append]
  · simp [slice, List.take_append, List.drop_append, Nat.add_assoc]
  · simp [slice, List.take_append, Nat.add_assoc]
    exact List.take_of_length_le (Nat.le_add_right _ _)

/-- **Segment form of `AnswersCompose`.** Two equal-length pairs of segments
    agreeing on their first and on their second half agree concatenated —
    the splitting-anywhere associativity Gibbons's third homomorphism lemma
    asks for. -/
theorem seg_compose (hloc : QueryLocal q) (hac : AnswersCompose q) (a : Nat)
    (s s' t t' : List Entry) (hs : s.length = s'.length) (ht : t.length = t'.length)
    (h1 : ans q a s = ans q a s') (h2 : ans q (a + s.length) t = ans q (a + s.length) t') :
    ans q a (s ++ t) = ans q a (s' ++ t') := by
  let u : List Entry := List.replicate a default
  have hu : u.length = a := by simp [u]
  have L : (u ++ s ++ t).length = a + s.length + t.length := by simp [u]; omega
  have L' : (u ++ s' ++ t').length = a + s.length + t.length := by simp [u]; omega
  have ⟨A1, A2, A3⟩ := slice_three u s t
  have ⟨B1, B2, B3⟩ := slice_three u s' t'
  rw [hu] at A1 A2 A3 B1 B2 B3
  rw [← hs] at B1 B2 B3; rw [← ht] at B2 B3
  have key := hac a (a + s.length) (a + s.length + t.length) (u ++ s ++ t) (u ++ s' ++ t')
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by omega)
    (by rw [q_eq_ans hloc, q_eq_ans hloc, A1, B1]; exact h1)
    (by rw [q_eq_ans hloc, q_eq_ans hloc, A2, B2]; exact h2)
  rw [q_eq_ans hloc, q_eq_ans hloc, A3, B3] at key
  exact key

/-! ## The answers' syntactic quotient, consolidated -/

/-- Unit, zero, and the classes of segments. -/
inductive Cl (Q : Type) where
  | one
  | zero
  | cls (x : Q)

variable (q)

/-- Concatenate adjacent segments; zero otherwise. -/
def segOp (x y : Nat × List Entry) : Cl (Quotient (segSetoid q)) :=
  if x.1 + x.2.length = y.1 then .cls (Quotient.mk _ (x.1, x.2 ++ y.2)) else .zero

variable {q}

theorem segOp_resp (hloc : QueryLocal q) (hac : AnswersCompose q) (x y x' y' : Nat × List Entry)
    (hx : segRel q x x') (hy : segRel q y y') : segOp q x y = segOp q x' y' := by
  obtain ⟨a, s⟩ := x; obtain ⟨b, t⟩ := y; obtain ⟨a', s'⟩ := x'; obtain ⟨b', t'⟩ := y'
  obtain ⟨rfl, hs, h1⟩ := hx; obtain ⟨rfl, ht, h2⟩ := hy
  simp only at hs ht h1 h2
  unfold segOp
  simp only [hs]
  by_cases hadj : a + s'.length = b
  · rw [if_pos hadj, if_pos hadj]
    apply congrArg Cl.cls
    apply Quotient.sound
    refine ⟨rfl, by simp [hs, ht], ?_⟩
    apply seg_compose hloc hac a s s' t t' hs ht h1
    rw [hs, hadj]; exact h2
  · rw [if_neg hadj, if_neg hadj]

variable (hloc : QueryLocal q) (hac : AnswersCompose q)

/-- The consolidated operation on classes: unit and zero absorb as their
    names say, and two genuine classes combine by `segOp`, well-defined by
    `segOp_resp`. -/
def clOp : Cl (Quotient (segSetoid q)) → Cl (Quotient (segSetoid q)) → Cl (Quotient (segSetoid q))
  | .one, y => y
  | .zero, _ => .zero
  | .cls x, .one => .cls x
  | .cls _, .zero => .zero
  | .cls x, .cls y => Quotient.lift₂ (segOp q) (segOp_resp hloc hac) x y

theorem segOp_assoc (x y z : Nat × List Entry) :
    clOp hloc hac (segOp q x y) (.cls (Quotient.mk _ z))
      = clOp hloc hac (.cls (Quotient.mk _ x)) (segOp q y z) := by
  obtain ⟨a, s⟩ := x; obtain ⟨b, t⟩ := y; obtain ⟨c, u⟩ := z
  unfold segOp
  by_cases h1 : a + s.length = b <;> by_cases h2 : b + t.length = c
  · rw [if_pos h1, if_pos h2]
    show segOp q (a, s ++ t) (c, u) = segOp q (a, s) (b, t ++ u)
    have h3 : a + (s ++ t).length = c := by simp; omega
    unfold segOp
    dsimp only
    rw [if_pos h3, if_pos h1, List.append_assoc]
  · rw [if_pos h1, if_neg h2]
    show segOp q (a, s ++ t) (c, u) = .zero
    have h3 : ¬ a + (s ++ t).length = c := by simp; omega
    unfold segOp
    dsimp only
    rw [if_neg h3]
  · rw [if_neg h1, if_pos h2]
    show Cl.zero = segOp q (a, s) (b, t ++ u)
    unfold segOp
    dsimp only
    rw [if_neg h1]
  · rw [if_neg h1, if_neg h2]; rfl

/-- **The consolidated answer monoid**: the answers' syntactic quotient,
    with a unit for the empty segment and a zero for non-adjacent pairs —
    `clOp`'s associativity is exactly `AnswersCompose`'s splitting-anywhere
    law, Gibbons's third homomorphism theorem at this domain. -/
def clMonoid : FoldMonoid (Cl (Quotient (segSetoid q))) where
  op := clOp hloc hac
  e := .one
  assoc x y z := by
    cases x with
    | one => rfl
    | zero => rfl
    | cls x =>
      cases y with
      | one => cases z <;> rfl
      | zero => cases z <;> rfl
      | cls y =>
        cases z with
        | one =>
          induction x using Quotient.ind; induction y using Quotient.ind
          show clOp hloc hac (segOp q _ _) .one = segOp q _ _
          cases segOp q _ _ <;> rfl
        | zero =>
          induction x using Quotient.ind; induction y using Quotient.ind
          show clOp hloc hac (segOp q _ _) .zero = .zero
          cases segOp q _ _ <;> rfl
        | cls z =>
          induction x using Quotient.ind; induction y using Quotient.ind
          induction z using Quotient.ind
          exact segOp_assoc hloc hac _ _ _
  id_left _ := rfl
  id_right x := by cases x <;> rfl

/-- Each entry lifted to its own one-entry segment, at its index. -/
def μ : PositionalMeasure (fun _ _ => Cl (Quotient (segSetoid q))) Entry :=
  fun i e => .cls (Quotient.mk _ (i, [e]))

/-- The finalizer: the answer of the class; the empty window's answer at the
    unit. -/
def fin {a _b : Nat} : Cl (Quotient (segSetoid q)) → Val
  | .one => ans q a []
  | .zero => ans q a []
  | .cls x => Quotient.lift (fun p : Nat × List Entry => ans q p.1 p.2)
      (fun x y (h : segRel q x y) => h.2.2) x

theorem castEnd_flat {N : Type} {a b b' : Nat} (h : b = b') (x : N) :
    castEnd (M := fun _ _ => N) (a := a) h x = x := by
  subst h; rfl

theorem fold_shape (w : Record Entry) (a : Nat) :
    ∀ (n : Nat) (hb : a + n ≤ w.length),
      positionalFoldAux (flat (clMonoid hloc hac)) (μ (q := q)) w a n hb
        = if n = 0 then .one else .cls (Quotient.mk _ (a, slice w a (a + n)))
  | 0, _ => rfl
  | n + 1, hb => by
      show clOp hloc hac (positionalFoldAux (flat (clMonoid hloc hac)) (μ (q := q)) w a n _)
        (.cls (Quotient.mk _ (a + n, [w[a + n]'(by omega)]))) = _
      rw [fold_shape w a n (by omega)]
      simp only [Nat.add_one_ne_zero, if_false]
      by_cases hn : n = 0
      · subst hn
        rw [if_pos rfl]
        show Cl.cls _ = Cl.cls _
        rw [slice_one w (by omega)]
        rfl
      · rw [if_neg hn]
        show segOp q _ _ = _
        unfold segOp
        have hl := length_slice w (Nat.le_add_right a n) (by omega : a + n ≤ w.length)
        have hadj : a + (slice w a (a + n)).length = a + n := by omega
        rw [if_pos hadj, ← slice_succ w (Nat.le_add_right a n) (by omega)]
        rfl

theorem fold_eq (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    positionalFold (flat (clMonoid hloc hac)) (μ (q := q)) w a b hab hb
      = if a = b then .one else .cls (Quotient.mk _ (a, slice w a b)) := by
  unfold positionalFold
  rw [castEnd_flat, fold_shape hloc hac w a (b - a) (by omega)]
  by_cases h : a = b
  · subst h; simp
  · have : b - a ≠ 0 := by omega
    rw [if_neg this, if_neg h]
    have : a + (b - a) = b := by omega
    rw [this]

/-- **The query IS the window query of this construction.** -/
theorem q_is_windowQuery (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    q a b w hab hb = windowQuery (flat (clMonoid hloc hac)) (μ (q := q))
      (fun {a b} => @fin Entry Val _ q a b) a b w hab hb := by
  unfold windowQuery
  rw [fold_eq hloc hac, q_eq_ans hloc]
  by_cases h : a = b
  · subst h; rw [if_pos rfl, slice_self]; rfl
  · rw [if_neg h]; rfl

/-! ### Realized summaries have one of two shapes, and `fin` separates them -/

/-- A summary at `[a, b)` either is the unit (`a = b`) or is the class of a
    genuine, nonempty segment reading exactly `[a, b)`. -/
def Shape (a b : Nat) (m : Cl (Quotient (segSetoid q))) : Prop :=
  (a = b ∧ m = .one) ∨ (∃ s : List Entry, s ≠ [] ∧ a + s.length = b ∧ m = .cls (Quotient.mk _ (a, s)))

theorem fold_shape' (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    Shape (q := q) a b (positionalFold (flat (clMonoid hloc hac)) (μ (q := q)) w a b hab hb) := by
  rw [fold_eq hloc hac]
  by_cases h : a = b
  · left; exact ⟨h, by rw [if_pos h]⟩
  · right
    have hl := length_slice w hab hb
    refine ⟨slice w a b, fun he => by rw [he] at hl; simp at hl; omega, by omega, by rw [if_neg h]⟩

omit [Inhabited Entry] in
theorem last_present {N : Type} (w : Record Entry) :
    ∀ (c : List (Σ blk : Block, (fun _ _ => N) blk.1 (blk.1 + blk.2))) (a b : Nat),
      c ≠ [] → Consecutive (c.map Sigma.fst) a → a + sumLen (M := fun _ _ => N) c = b →
      (∀ p ∈ c, p.1.1 + p.1.2 ≤ w.length) → b ≤ w.length
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [⟨⟨off, len⟩, m⟩], a, b, _, hcons, heq, hp => by
      have h1 : off = a := hcons.1
      have := hp ⟨⟨off, len⟩, m⟩ (List.mem_singleton.mpr rfl)
      have hs : sumLen (M := fun _ _ => N)
          [(⟨⟨off, len⟩, m⟩ : Σ blk : Block, (fun _ _ => N) blk.1 (blk.1 + blk.2))] = len := rfl
      simp only at this; omega
  | ⟨⟨off, len⟩, m⟩ :: p :: rest, a, b, _, hcons, heq, hp => by
      have hc2 : Consecutive ((p :: rest).map Sigma.fst) (a + len) := by
        obtain ⟨h1, h2⟩ := hcons
        subst h1; exact h2
      have hs : sumLen (M := fun _ _ => N) (⟨⟨off, len⟩, m⟩ :: p :: rest :
          List (Σ blk : Block, (fun _ _ => N) blk.1 (blk.1 + blk.2))) = len + sumLen (M := fun _ _ => N) (p :: rest) := rfl
      exact last_present w (p :: rest) (a + len) b (List.cons_ne_nil _ _) hc2 (by omega)
        (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))

/-- `fin` is injective on summaries with the same shape. -/
theorem shape_inj (a b : Nat) (m m' : Cl (Quotient (segSetoid q)))
    (hm : Shape (q := q) a b m) (hm' : Shape (q := q) a b m')
    (hf : fin (q := q) (a := a) (_b := b) m = fin (q := q) (a := a) (_b := b) m') : m = m' := by
  rcases hm with ⟨hab, rfl⟩ | ⟨s, hs, hl, rfl⟩ <;> rcases hm' with ⟨hab', rfl⟩ | ⟨s', hs', hl', rfl⟩
  · rfl
  · exfalso; cases s' with
    | nil => exact hs' rfl
    | cons _ _ => simp at hl'; omega
  · exfalso; cases s with
    | nil => exact hs rfl
    | cons _ _ => simp at hl; omega
  · apply congrArg Cl.cls
    exact Quotient.sound ⟨rfl, (by show s.length = s'.length; omega), hf⟩

/-! ### Sufficiency, at every commitment -/

/-- **Sufficiency.** At every commitment, a locally-readable query whose
    answers compose has a sound, complete, non-over-revealing recombining
    scheme: the consolidated monoid, lifted and opened honestly, covered by
    the binary cover. -/
theorem sufficiency {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    let Γm := flat (clMonoid hloc hac)
    let Op := (honestOpener Γm Γ (μ (q := q))).openBlock
    Sound Γm Γ Op (fun {a b} => @fin Entry Val _ q a b) q ∧
      Complete Γm Γ Op (fun {a b} => @fin Entry Val _ q a b) q ∧
      NonOverRevealing Γm Γ Op (fun {a b} => @fin Entry Val _ q a b) := by
  intro Γm Op
  have hq := q_is_windowQuery hloc hac
  have hS := sound_of_openingSound Γm Γ (honestOpener Γm Γ (μ (q := q))) (μ (q := q))
    (fun {a b} => @fin Entry Val _ q a b) (honestOpener_sound Γm Γ (μ (q := q)))
  have hC := complete_of_openingCompleteOn Γm Γ (honestOpener Γm Γ (μ (q := q))) binaryCover
    (μ (q := q)) (fun {a b} => @fin Entry Val _ q a b) (fun _ => True)
    (honestOpener_complete Γm Γ (μ (q := q)) _) (fun _ _ _ _ => trivial)
  refine ⟨?_, ?_, ?_⟩
  · intro w a b hab hb c v hv
    rw [hq w a b hab hb]; exact hS w a b hab hb c v hv
  · intro w a b hab hb
    rw [hq w a b hab hb]; exact hC w a b hab hb
  · -- every realized summary has a shape, and `fin` is injective on shapes
    have realized_shape : ∀ (a b : Nat) (m : Cl (Quotient (segSetoid q))),
        Realized Γm Γ Op (a := a) (b := b) m → Shape (q := q) a b m := by
      rintro a b m ⟨w, c, hcons, heq, hopen, rfl⟩
      have hhonest : ∀ p ∈ c, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm (μ (q := q)) w p.1 hp :=
        fun p hp => honestOpener_sound Γm Γ (μ (q := q)) w p.1 p.2 (hopen p hp)
      cases c with
      | nil =>
        have hab : a = b := by simpa [sumLen_nil] using heq
        subst hab
        left; exact ⟨rfl, castEnd_flat _ _⟩
      | cons p rest =>
        have hb := last_present w (p :: rest) a b (List.cons_ne_nil _ _) hcons heq
          (fun p' hp' => (hhonest p' hp').1)
        rw [boundaryRecombine_honest Γm (μ (q := q)) w (p :: rest) a b hcons heq hhonest hb]
        exact fold_shape' hloc hac w a b _ hb
    exact fun a b m m' hm hm' hf =>
      shape_inj a b m m' (realized_shape a b m hm) (realized_shape a b m' hm') hf

end Segments

/-! ## The characterization -/

/-- **The boundary, as a characterization.** At every commitment to the log,
    a window query's answers compose exactly when it has a sound, complete,
    non-over-revealing recombining scheme; and then it has one over a flat
    monoid — the limit of recombining certificates is answer-composition,
    and nothing beyond it. -/
theorem boundary_iff [Inhabited Entry] {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (q : WQ Entry Val) (hloc : QueryLocal q) :
    AnswersCompose q ↔
      ∃ (N : Type) (CM : FoldMonoid N) (Op : Comm → (blk : Block) → N → Prop)
        (finalize : ∀ {_a _b : Nat}, N → Val),
        Sound (flat CM) Γ Op (fun {a b} => @finalize a b) q ∧
          Complete (flat CM) Γ Op (fun {a b} => @finalize a b) q ∧
          NonOverRevealing (flat CM) Γ Op (fun {a b} => @finalize a b) := by
  constructor
  · intro hac
    exact ⟨_, clMonoid hloc hac, _, fun {a b} => @fin Entry Val _ q a b, sufficiency hloc hac Γ⟩
  · rintro ⟨N, CM, Op, finalize, hs, hc, hn⟩
    exact necessity (flat CM) Γ Op finalize q hloc hs hc hn

/-! ## Composing answers is the answers being their own syntactic quotient -/

/-- The syntactic congruence of `q` at start `a`: same length, and no
    surrounding context tells the two segments apart — the residual
    equivalence Myhill–Nerode reads at this domain. -/
def Synt [Inhabited Entry] (q : WQ Entry Val) (a : Nat) (s s' : List Entry) : Prop :=
  s.length = s'.length ∧ ∀ u v : List Entry, u.length ≤ a →
    ans q (a - u.length) (u ++ s ++ v) = ans q (a - u.length) (u ++ s' ++ v)

/-- **Myhill–Nerode for window queries.** Composing answers is exactly the
    answers' own syntactic congruence: two equal-length segments give the
    same answer exactly when no context distinguishes them. -/
theorem answersCompose_iff_syntactic [Inhabited Entry] (q : WQ Entry Val) (hloc : QueryLocal q) :
    AnswersCompose q ↔ ∀ a (s s' : List Entry), s.length = s'.length →
      (ans q a s = ans q a s' ↔ Synt q a s s') := by
  constructor
  · intro hac a s s' hl
    refine ⟨fun h => ⟨hl, fun u v hu => ?_⟩, fun ⟨_, h⟩ => by simpa using h [] [] (Nat.zero_le _)⟩
    have hua : a - u.length + u.length = a := by omega
    have e1 : ans q (a - u.length) (u ++ s) = ans q (a - u.length) (u ++ s') :=
      seg_compose hloc hac (a - u.length) u u s s' rfl hl rfl (by rw [hua]; exact h)
    exact seg_compose hloc hac (a - u.length) (u ++ s) (u ++ s') v v (by simp [hl]) rfl e1 rfl
  · intro hsyn a b c w w' hab hbc hc hc' h1 h2
    rw [q_eq_ans hloc] at h1 h2 ⊢; rw [q_eq_ans hloc] at h1 h2 ⊢
    have lx := length_slice w hab (Nat.le_trans hbc hc)
    have lx' := length_slice w' hab (Nat.le_trans hbc hc')
    have ly := length_slice w hbc hc
    have ly' := length_slice w' hbc hc'
    rw [slice_append w hab hbc hc, slice_append w' hab hbc hc']
    -- x ~ x' at a, with v := y
    obtain ⟨_, sx⟩ := (hsyn a _ _ (by omega)).mp h1
    have e1 := sx [] (slice w b c) (Nat.zero_le _)
    simp only [List.nil_append, List.length_nil, Nat.sub_zero] at e1
    -- y ~ y' at b, with u := x'
    obtain ⟨_, sy⟩ := (hsyn b _ _ (by omega)).mp h2
    have e2 := sy (slice w' a b) [] (by omega)
    have hba : b - (slice w' a b).length = a := by omega
    rw [hba] at e2
    simp only [List.append_nil] at e2
    exact e1.trans e2

/-! ## The carrier is forced -/

section Carrier

variable {Comm : Type} {M : Nat → Nat → Type}
variable (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
variable (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
variable (finalize : ∀ {a b : Nat}, M a b → Val)
variable (q : WQ Entry Val)

/-- A summary accepted for `[a, b)` against a record that has the window. -/
def AcceptedIn (a b : Nat) (m : M a b) : Prop :=
  ∃ (w : Record Entry) (_ : a ≤ b) (_ : b ≤ w.length) (c : Cert M)
    (hcons : Consecutive (c.map Sigma.fst) a) (heq : a + sumLen c = b),
    (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧ recombine Γm c a b hcons heq = m

/-- **The carrier is the answers.** For any sound, complete,
    non-over-revealing recombining scheme, at every window `[a, b)`,
    `finalize` is a bijection from the summaries accepted inside some record
    onto the query's answers: nothing is chosen, the answers themselves are
    what a non-over-revealing finalizer's carrier must be. -/
theorem carrier_is_answers (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hnor : NonOverRevealing Γm Γ Op finalize)
    (a b : Nat) :
    (∀ m, AcceptedIn Γm Γ Op a b m →
        ∃ (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length), finalize m = q a b w hab hb) ∧
    (∀ m m', AcceptedIn Γm Γ Op a b m → AcceptedIn Γm Γ Op a b m' →
        finalize m = finalize m' → m = m') ∧
    (∀ (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length),
        ∃ m, AcceptedIn Γm Γ Op a b m ∧ finalize m = q a b w hab hb) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro m ⟨w, hab, hb, c, hcons, heq, hopen, rfl⟩
    exact ⟨w, hab, hb, hsound w a b hab hb c _ ⟨hcons, heq, hopen, rfl⟩⟩
  · rintro m m' ⟨w, _, _, c, hcons, heq, hopen, rfl⟩ ⟨w', _, _, c', hcons', heq', hopen', rfl⟩ hf
    exact hnor a b _ _ ⟨w, c, hcons, heq, hopen, rfl⟩ ⟨w', c', hcons', heq', hopen', rfl⟩ hf
  · intro w hab hb
    obtain ⟨c, hcons, heq, hopen, hv⟩ := hcomp w a b hab hb
    exact ⟨_, ⟨w, hab, hb, c, hcons, heq, hopen, rfl⟩, hv⟩

end Carrier

/-! ## Without non-over-revealing, every window query qualifies -/

section Free

variable [Inhabited Entry]

omit [Inhabited Entry] in
/-- The record read into the list monoid and folded back onto a list is the
    list: `foldAll` at `listMonoid` is the identity, which is what lets the
    free scheme answer straight from the opened window's own entries. -/
theorem foldAll_list_id (s : List Entry) :
    foldAll (listMonoid Entry) (fun e' => [e']) s = s := by
  induction s with
  | nil => rfl
  | cons e es ih =>
      show foldAll (listMonoid Entry) (fun e' => [e']) ([e] ++ es) = e :: es
      rw [foldAll_append, ih]
      rfl

/-- The free scheme's finalizer: the answer of the opened window itself. -/
def finA (q : WQ Entry Val) {a _b : Nat} (l : List Entry) : Val := ans q a l

/-- **The free scheme.** Without `NonOverRevealing`, the boundary bounds
    nothing: every locally-readable window query has a sound and complete
    recombining scheme at every commitment, over the free (list) monoid —
    open each block's entries, recombine by concatenation, and answer from
    the opened window itself. Only `NonOverRevealing` is what excludes this
    scheme and forces the answers' own syntactic quotient instead. -/
theorem free_scheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (q : WQ Entry Val) (hloc : QueryLocal q) :
    let Γm := flat (listMonoid Entry)
    let μ : PositionalMeasure (fun _ _ => List Entry) Entry := fun _ e => [e]
    let Op := (honestOpener Γm Γ μ).openBlock
    Sound Γm Γ Op (fun {a b} => @finA _ _ _ q a b) q ∧
      Complete Γm Γ Op (fun {a b} => @finA _ _ _ q a b) q := by
  intro Γm μ Op
  have hq : ∀ w a b (hab : a ≤ b) (hb : b ≤ w.length),
      q a b w hab hb = windowQuery Γm μ (fun {a b} => @finA _ _ _ q a b) a b w hab hb := by
    intro w a b hab hb
    unfold windowQuery
    rw [positionalFold_flat (listMonoid Entry) (fun e => [e]) w hab hb,
      rangeFold_eq_foldAll_slice, foldAll_list_id, q_eq_ans hloc]
    rfl
  have hS := sound_of_openingSound Γm Γ (honestOpener Γm Γ μ) μ (fun {a b} => @finA _ _ _ q a b)
    (honestOpener_sound Γm Γ μ)
  have hC := complete_of_openingCompleteOn Γm Γ (honestOpener Γm Γ μ) binaryCover μ
    (fun {a b} => @finA _ _ _ q a b) (fun _ => True) (honestOpener_complete Γm Γ μ _)
    (fun _ _ _ _ => trivial)
  refine ⟨fun w a b hab hb c v hv => ?_, fun w a b hab hb => ?_⟩
  · rw [hq w a b hab hb]; exact hS w a b hab hb c v hv
  · rw [hq w a b hab hb]; exact hC w a b hab hb

end Free

end BoundaryIff
end Log
