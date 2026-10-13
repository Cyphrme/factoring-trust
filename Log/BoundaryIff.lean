import Log.WindowScheme

set_option autoImplicit false

/-!
# Log.BoundaryIff — the boundary, as a characterization

**Rank: structures (3), the log; the certificate side.** It reads the
boundary theorem (`Log.Boundary`) and the bounded window scheme
(`Log.WindowScheme`), and contributes the boundary as an iff
(`boundary_iff`, a theorem), together with its necessity half for any
recombining scheme (`necessity`) and the calculus's fold atoms as window
queries it admits (`foldQuery_scheme`).

`Log.Boundary.representation` reads a sound, complete,
non-over-revealing window scheme into a finalized window-local homomorphism: the
boundary stated as a bound. This module states it the
other way too, so that it reads as the characterization the rest of the
development is shaped around: a window query has such a scheme **exactly
when** its answers compose — equal answers on `[a, b)` and on `[b, c)` give
equal answers on `[a, c)` (`AnswersCompose`, `boundary_iff`). Necessity holds
for *any* recombining scheme (`necessity`), over any monoid and any measure
of indexed entries, so no recombining scheme reaches past it; sufficiency
builds one scheme that does — the answers' own syntactic quotient,
consolidated with a unit and a zero, each entry measured as its one-entry
segment at its index, opened by the honest opener and covered by the binary
cover (`sufficiency`). The boundary
is **the limit of recombining certificates**: nothing a scheme built this
way could check that composing answers does not already settle, and nothing
composing answers settles that such a scheme could not be built to check.

Two further facts sharpen what the iff says. First, composing answers is
exactly the answers being their own syntactic congruence
(`answersCompose_iff_syntactic`): two segments of the same length are
interchangeable in every surrounding context exactly when they give the same
answer, which is the syntactic congruence of a language, read for window
queries (credit: J. Myhill's syntactic congruence; Nerode's congruence is
its one-sided form). Second, sufficiency is the "if" half of Gibbons's
characterization of homomorphisms (credit: J. Gibbons, *The Third
Homomorphism Theorem*, J. Funct. Program. 6(4), 1996, Lemma 4.3: a list
function is a homomorphism exactly when equal values on two pairs of lists
give equal values on their concatenations). `AnswersCompose` is that
lemma's condition, and where Gibbons combines two values through a right
inverse of the function, the construction here combines two answer
classes through the answers' quotient (`clOp`): well defined because the
answers compose (`segOp_resp`, through `seg_compose`), and associative
because concatenation is (`segOp_assoc`). The fold of a window in the
consolidated monoid is then the window's own class (`fold_eq`, by
induction along the window, `fold_shape`).

Succinct arguments (J. Kilian, STOC 1992; S. Micali, *Computationally sound
proofs*, SIAM J. Comput. 30(4), 2000) — a scheme whose acceptance is
checked against a root rather than by recombining opened summaries through
a monoid — and streaming interactive proofs (G. Cormode, J. Thaler and K.
Yi, *Verifying computations with streaming interactive proofs*, PVLDB 5(1),
2011) lie outside what this module characterizes:
`boundary_iff`'s scheme shape is `Log.Boundary`'s `Sound`, which
factors acceptance through a monoid's own `op`/`e`, definitionally,
not as a hypothesis on an arbitrary verifier; a scheme whose acceptance has
another shape is simply not a value of the existential the iff quantifies
over.
-/

namespace Log.BoundaryIff

open Factoring Log Log.Indexed Log.Boundary Log.Window

variable {Entry Val : Type}

/-- **The answers compose**: equal answers on `[a, b)` and on `[b, c)` give
    equal answers on `[a, c)`. -/
def AnswersCompose (q : Summary Val Entry) : Prop :=
  ∀ (a b c : Nat) (w w' : Record Entry) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.length) (hc' : c ≤ w'.length),
    q a b w hab (Nat.le_trans hbc hc) = q a b w' hab (Nat.le_trans hbc hc') →
    q b c w hbc hc = q b c w' hbc hc' →
    q a c w (Nat.le_trans hab hbc) hc = q a c w' (Nat.le_trans hab hbc) hc'

/-! ## Necessity, at any recombining scheme -/

/-- **Necessity.** Any recombining scheme — any monoid, any opener — whose
    query is window-local, sound, complete and non-over-revealing has
    composing answers: what its summaries read buys nothing the composition
    law does not already grant. -/
theorem necessity {Comm M : Type} (Γm : FoldMonoid M)
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → Block → M → Prop)
    (finalize : Nat → Nat → M → Val) (q : Summary Val Entry)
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
    ((congrArg (finalize a c) hm).trans (h_finalize Γm Γ Op finalize q hcomp a c w' _ hc'))

/-! ## Answers on segments -/

section Segments

variable [Inhabited Entry] (q : Summary Val Entry)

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

variable {q}

/-- A window-local query's answer on `[a, b)` is `ans` of the slice it
    reads. -/
theorem q_eq_ans (hloc : QueryLocal q) (w : Record Entry) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ w.length) : q a b w hab hb = ans q a (slice w a b) := by
  have hl := length_slice w hab hb
  have hb2 : a + (slice w a b).length = b := by omega
  unfold ans
  rw [q_congr_b q hb2.symm w hab hb (Nat.le_add_right _ _) (by omega)]
  apply hloc
  rw [slice_pad, hb2]

/-- Segments of one answer at one start and length. -/
def segRel (q : Summary Val Entry) (x y : Nat × List Entry) : Prop :=
  x.1 = y.1 ∧ x.2.length = y.2.length ∧ ans q x.1 x.2 = ans q y.1 y.2

/-- The syntactic quotient of segments: same start, same length, same
    answer. -/
def segSetoid (q : Summary Val Entry) : Setoid (Nat × List Entry) where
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
    the condition of Gibbons's Lemma 4.3, at segments. -/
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
    with a unit for the empty segment and a zero for non-adjacent pairs.
    `clOp` is well defined because the answers compose (`segOp_resp`) and
    associative because concatenation is (`segOp_assoc`): the "if" half of
    Gibbons's Lemma 4.3, the answers' quotient in place of his right
    inverse. -/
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

/-- The measure: each entry as its own one-entry segment, at its index. -/
def μ : Entry × Nat → Cl (Quotient (segSetoid q)) :=
  fun p => .cls (Quotient.mk _ (p.2, [p.1]))

/-- The finalizer: the answer of the class; the empty window's answer at the
    unit. -/
def fin (a _b : Nat) : Cl (Quotient (segSetoid q)) → Val
  | .one => ans q a []
  | .zero => ans q a []
  | .cls x => Quotient.lift (fun p : Nat × List Entry => ans q p.1 p.2)
      (fun x y (h : segRel q x y) => h.2.2) x

theorem fold_shape (w : Record Entry) (a : Nat) :
    ∀ (n : Nat), a + n ≤ w.length →
      indexedFold (clMonoid hloc hac) (μ (q := q)) w a (a + n)
        = if n = 0 then .one else .cls (Quotient.mk _ (a, slice w a (a + n)))
  | 0, _ => indexedFold_self _ _ w a
  | n + 1, hb => by
      show indexedFold (clMonoid hloc hac) (μ (q := q)) w a (a + n + 1) = _
      rw [indexedFold_succ _ _ w (Nat.le_add_right a n) (by omega), fold_shape w a n (by omega)]
      show clOp hloc hac _ (.cls (Quotient.mk _ (a + n, [w[a + n]'(by omega)]))) = _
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
    indexedFold (clMonoid hloc hac) (μ (q := q)) w a b
      = if a = b then .one else .cls (Quotient.mk _ (a, slice w a b)) := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [fold_shape hloc hac w a n hb]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h, if_neg (by omega)]

/-- **The query IS the window query of this construction.** -/
theorem q_is_windowQuery (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    q a b w hab hb = windowQuery (clMonoid hloc hac) (μ (q := q)) (fin (q := q)) a b w hab hb := by
  unfold windowQuery
  rw [fold_eq hloc hac w a b hab hb, q_eq_ans hloc]
  by_cases h : a = b
  · subst h; rw [if_pos rfl, slice_self]; rfl
  · rw [if_neg h]; rfl

/-! ### Realized summaries have one of two shapes, and `fin` separates them -/

/-- A summary at `[a, b)` either is the unit (`a = b`) or is the class of a
    genuine, nonempty segment reading exactly `[a, b)`. -/
def Shape (a b : Nat) (m : Cl (Quotient (segSetoid q))) : Prop :=
  (a = b ∧ m = .one) ∨ (∃ s : List Entry, s ≠ [] ∧ a + s.length = b ∧ m = .cls (Quotient.mk _ (a, s)))

theorem fold_shape' (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    Shape (q := q) a b (indexedFold (clMonoid hloc hac) (μ (q := q)) w a b) := by
  rw [fold_eq hloc hac w a b hab hb]
  by_cases h : a = b
  · left; exact ⟨h, by rw [if_pos h]⟩
  · right
    have hl := length_slice w hab hb
    refine ⟨slice w a b, fun he => by rw [he] at hl; simp at hl; omega, by omega, by rw [if_neg h]⟩

omit [Inhabited Entry] in
/-- A nonempty tiling of `[a, b)` whose blocks are present in `w` ends inside
    `w`: its last block ends at `b`. -/
theorem last_present {N : Type} (w : Record Entry) :
    ∀ (c : Cert N) (a b : Nat), c ≠ [] → Consecutive (c.map Prod.fst) a → a + sumLen c = b →
      (∀ p ∈ c, p.1.1 + p.1.2 ≤ w.length) → b ≤ w.length
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [((off, len), m)], a, b, _, hcons, heq, hp => by
      have h1 : off = a := hcons.1
      have := hp ((off, len), m) (List.mem_singleton.mpr rfl)
      have hs : sumLen [(((off, len), m) : Block × N)] = len := rfl
      simp only at this; omega
  | ((off, len), m) :: p :: rest, a, b, _, hcons, heq, hp => by
      have hc2 : Consecutive ((p :: rest).map Prod.fst) (a + len) := by
        obtain ⟨h1, h2⟩ := hcons
        subst h1; exact h2
      have hs : sumLen (((off, len), m) :: p :: rest : Cert N) = len + sumLen (p :: rest) := rfl
      exact last_present w (p :: rest) (a + len) b (List.cons_ne_nil _ _) hc2 (by omega)
        (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))

/-- `fin` is injective on summaries with the same shape. -/
theorem shape_inj (a b : Nat) (m m' : Cl (Quotient (segSetoid q)))
    (hm : Shape (q := q) a b m) (hm' : Shape (q := q) a b m')
    (hf : fin (q := q) a b m = fin (q := q) a b m') : m = m' := by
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

/-- **Sufficiency.** At every commitment, a window-local query whose
    answers compose has a sound, complete, non-over-revealing recombining
    scheme: the consolidated monoid, each entry measured at its index, opened
    honestly and covered by the binary cover. -/
theorem sufficiency {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    let Γm := clMonoid hloc hac
    let Op := (honestOpener Γm Γ (μ (q := q))).openBlock
    Sound Γm Γ Op (fin (q := q)) q ∧ Complete Γm Γ Op (fin (q := q)) q ∧
      NonOverRevealing Γm Γ Op (fin (q := q)) := by
  intro Γm Op
  have hq := q_is_windowQuery hloc hac
  have hS := sound_of_openingSound Γm Γ (honestOpener Γm Γ (μ (q := q))) (μ (q := q)) (fin (q := q))
    (honestOpener_sound Γm Γ (μ (q := q)))
  have hC := complete_of_openingCompleteOn Γm Γ (honestOpener Γm Γ (μ (q := q))) binaryCover
    (μ (q := q)) (fin (q := q)) (fun _ => True) (honestOpener_complete Γm Γ (μ (q := q)) _)
    (fun _ _ _ _ => trivial)
  refine ⟨?_, ?_, ?_⟩
  · intro w a b hab hb c v hv
    rw [hq w a b hab hb]; exact hS w a b hab hb c v hv
  · intro w a b hab hb
    rw [hq w a b hab hb]; exact hC w a b hab hb
  · -- every realized summary has a shape, and `fin` is injective on shapes
    have realized_shape : ∀ (a b : Nat) (m : Cl (Quotient (segSetoid q))),
        Realized Γm Γ Op a b m → Shape (q := q) a b m := by
      rintro a b m ⟨w, c, hcons, heq, hopen, rfl⟩
      have hhonest := fun p hp => honestOpener_sound Γm Γ (μ (q := q)) w p.1 p.2 (hopen p hp)
      cases c with
      | nil =>
        have hab : a = b := by simpa [sumLen] using heq
        subst hab
        left; exact ⟨rfl, rfl⟩
      | cons p rest =>
        have hb := last_present w (p :: rest) a b (List.cons_ne_nil _ _) hcons heq
          (fun p' hp' => (hhonest p' hp').1)
        rw [recombine_honest Γm (μ (q := q)) w (p :: rest) a hcons (fun p' hp' => (hhonest p' hp').2)
          (by omega), heq]
        exact fold_shape' hloc hac w a b (by omega) hb
    exact fun a b m m' hm hm' hf =>
      shape_inj a b m m' (realized_shape a b m hm) (realized_shape a b m' hm') hf

end Segments

/-! ## The characterization -/

/-- **The boundary, as a characterization.** At every commitment to the log,
    a window query's answers compose exactly when it has a sound, complete,
    non-over-revealing recombining scheme — the limit of recombining
    certificates is answer-composition, and nothing beyond it. -/
theorem boundary_iff [Inhabited Entry] {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (q : Summary Val Entry) (hloc : QueryLocal q) :
    AnswersCompose q ↔
      ∃ (N : Type) (CM : FoldMonoid N) (Op : Comm → Block → N → Prop)
        (finalize : Nat → Nat → N → Val),
        Sound CM Γ Op finalize q ∧ Complete CM Γ Op finalize q ∧ NonOverRevealing CM Γ Op finalize := by
  constructor
  · intro hac
    exact ⟨_, clMonoid hloc hac, _, fin (q := q), sufficiency hloc hac Γ⟩
  · rintro ⟨N, CM, Op, finalize, hs, hc, hn⟩
    exact necessity CM Γ Op finalize q hloc hs hc hn

/-! ## The join: a fold's summaries are what the boundary admits -/

section Join

variable {N : Type}

/-- A fold's window summary, read as a window query: the window's fold
    over indexed entries, through the fold monoid — the calculus's atoms,
    at `a = 0`. -/
def foldQuery (M : FoldMonoid N) (μ : Entry × Nat → N) : Summary N Entry :=
  fun a b w _ _ => indexedFold M μ w a b

theorem foldQuery_local (M : FoldMonoid N) (μ : Entry × Nat → N) : QueryLocal (foldQuery M μ) :=
  fun _ _ w w' _ _ _ hs => indexedFold_local M μ w w' hs

/-- **A fold's summaries compose**, by the split law: the window `[a, c)`
    reads the same whether folded directly or through `[a, b)` and
    `[b, c)`. -/
theorem foldQuery_answersCompose (M : FoldMonoid N) (μ : Entry × Nat → N) :
    AnswersCompose (foldQuery M μ) := by
  intro a b c w w' hab hbc hc hc' h1 h2
  simp only [foldQuery] at h1 h2 ⊢
  rw [indexedFold_split M μ w hab hbc hc, indexedFold_split M μ w' hab hbc hc', h1, h2]

/-- **The join.** Every fold's window summary — every fold atom's — has a
    sound, complete, non-over-revealing recombining scheme at every
    commitment to the log: the calculus's fold atoms are exactly the
    window queries `boundary_iff` admits, up to the finalizer. -/
theorem foldQuery_scheme [Inhabited Entry] {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (M : FoldMonoid N) (μ : Entry × Nat → N) :
    ∃ (N' : Type) (CM : FoldMonoid N') (Op : Comm → Block → N' → Prop)
      (finalize : Nat → Nat → N' → N),
      Sound CM Γ Op finalize (foldQuery M μ) ∧ Complete CM Γ Op finalize (foldQuery M μ) ∧
        NonOverRevealing CM Γ Op finalize :=
  (boundary_iff Γ (foldQuery M μ) (foldQuery_local M μ)).mp (foldQuery_answersCompose M μ)

end Join

/-! ## Composing answers is the answers being their own syntactic quotient -/

/-- The syntactic congruence of `q` at start `a`: same length, and no
    surrounding context tells the two segments apart: Myhill's syntactic
    congruence, read at this domain. -/
def Synt [Inhabited Entry] (q : Summary Val Entry) (a : Nat) (s s' : List Entry) : Prop :=
  s.length = s'.length ∧ ∀ u v : List Entry, u.length ≤ a →
    ans q (a - u.length) (u ++ s ++ v) = ans q (a - u.length) (u ++ s' ++ v)

/-- **Myhill's syntactic congruence, for window queries.** Composing
    answers is exactly the answers' own syntactic congruence: two
    equal-length segments give the same answer exactly when no context
    distinguishes them. -/
theorem answersCompose_iff_syntactic [Inhabited Entry] (q : Summary Val Entry) (hloc : QueryLocal q) :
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

variable {Comm M : Type}
variable (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
variable (Op : Comm → Block → M → Prop) (finalize : Nat → Nat → M → Val)
variable (q : Summary Val Entry)

/-- A summary accepted for `[a, b)` against a record that has the window. -/
def AcceptedIn (a b : Nat) (m : M) : Prop :=
  ∃ (w : Record Entry) (_ : a ≤ b) (_ : b ≤ w.length) (c : Cert M),
    Consecutive (c.map Prod.fst) a ∧ a + sumLen c = b ∧ (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧
      recombine Γm c = m

/-- **The carrier is the answers.** For any sound, complete,
    non-over-revealing recombining scheme, at every window `[a, b)`,
    `finalize a b` is a bijection from the summaries accepted inside some
    record onto the query's answers: nothing is chosen, the answers
    themselves are what a non-over-revealing finalizer's carrier must be. -/
theorem carrier_is_answers (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hnor : NonOverRevealing Γm Γ Op finalize)
    (a b : Nat) :
    (∀ m, AcceptedIn Γm Γ Op a b m →
        ∃ (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length), finalize a b m = q a b w hab hb) ∧
    (∀ m m', AcceptedIn Γm Γ Op a b m → AcceptedIn Γm Γ Op a b m' →
        finalize a b m = finalize a b m' → m = m') ∧
    (∀ (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length),
        ∃ m, AcceptedIn Γm Γ Op a b m ∧ finalize a b m = q a b w hab hb) := by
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

/-- The free scheme's finalizer: the answer of the opened window itself. -/
def finA (q : Summary Val Entry) (a _b : Nat) (l : List Entry) : Val := ans q a l

/-- **The free scheme.** Without `NonOverRevealing`, the boundary bounds
    nothing: every window-local query has a sound and complete
    recombining scheme at every commitment, over the free (list) monoid —
    open each block's entries, recombine by concatenation, and answer from
    the opened window itself (Bird's lemma at the identity,
    `Log.Indexed.foldAll_eq_of_isListHom`). Only `NonOverRevealing` is what
    excludes this scheme and forces the answers' own syntactic quotient
    instead. -/
theorem free_scheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (q : Summary Val Entry) (hloc : QueryLocal q) :
    let Γm := listMonoid Entry
    let μ : Entry × Nat → List Entry := fun p => [p.1]
    let Op := (honestOpener Γm Γ μ).openBlock
    Sound Γm Γ Op (finA q) q ∧ Complete Γm Γ Op (finA q) q := by
  intro Γm μ Op
  have hq : ∀ w a b (hab : a ≤ b) (hb : b ≤ w.length),
      q a b w hab hb = windowQuery Γm μ (finA q) a b w hab hb := by
    intro w a b hab hb
    unfold windowQuery
    rw [indexedFold_raw (listMonoid Entry) (fun e => [e]), rangeFold_eq_foldAll_slice,
      foldAll_eq_of_isListHom (listMonoid Entry) (fun l : List Entry => l) rfl (fun _ _ => rfl),
      q_eq_ans hloc]
    rfl
  have hS := sound_of_openingSound Γm Γ (honestOpener Γm Γ μ) μ (finA q) (honestOpener_sound Γm Γ μ)
  have hC := complete_of_openingCompleteOn Γm Γ (honestOpener Γm Γ μ) binaryCover μ (finA q)
    (fun _ => True) (honestOpener_complete Γm Γ μ _) (fun _ _ _ _ => trivial)
  refine ⟨fun w a b hab hb c v hv => ?_, fun w a b hab hb => ?_⟩
  · rw [hq w a b hab hb]; exact hS w a b hab hb c v hv
  · rw [hq w a b hab hb]; exact hC w a b hab hb

end Free

end Log.BoundaryIff
