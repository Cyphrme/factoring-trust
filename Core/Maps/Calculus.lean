import Core.Maps.Exits
import Core.Maps.Formers

/-!
# Core.Maps.Calculus — the calculus: terms typed from their atoms' form

**Rank: maps (2).** It reads the formers' stability
(`conditions_stable_formers` and ◆, `Core.Maps.Exits`; the rules of
`Core.Maps.Formers`) and the profile that records the three conditions
(`Profile`, `Core.Foundation.Model`). The calculus is trust owed carried
along the formers, one map among the maps: the types it calculates are
profiles, and its soundness is the foundation's conditions stable under each
former (`Term.sound`, that stability iterated). What it contributes is the
typing itself and its canonicity at this rank: the calculated type is the
typing the rules meet, `Profile.neg` and ◆'s induce (`Term.ty_eq_foldTy`),
◆'s rule is the best sound rule (`once_rule_best`), and the `∨` hypothesis
cannot be dropped (`or_needed`, a necessity witness). That the typing is
also the least sound typing is shown where the profiles are realized, at the
computable stratum (`Effective.Language.typing_least`, `atom_form_best`).

A **host** (`Host`) fixes a type of atoms, each atom's meaning (`den`) and
each atom's **calculated type, read off its form** (`kind`), never a
declared flag with an attached proof. What makes the reading sound is the
host's own obligation, proved once per host: its three soundness theorems,
`det_sound`, `given_sound`, `mono_sound`, say that whenever an atom's type
sets a bit, the condition that bit names holds of the atom's denotation.

A **term** (`Term`) over a host is built from its atoms by `∧`, `∨`, `¬`
and ◆ (`once`, `Core.Maps.Exits`). A term's denotation (`Term.den`) is the
connectives read pointwise; its calculated type (`Term.ty`) is the atom's
type at a leaf, the meet at `∧` and `∨` (certifiability needs both parts
checked, so a conjunction or disjunction is no more certifiable than its
weaker part — the meet is sound for `∨` only where the stratum's checkers
combine, `CertifiableOr`), `Profile.neg` at `¬` (negation keeps
determination and asserts nothing else, `Profile.Holds.not`), and ◆'s rule
at `once`: ◆ keeps determination and certifiability given the context, and
always makes monotonicity hold, whatever the term inside was. Since
`Profile.neg` clears certifiability and monotonicity, no term under `¬` at
its root is typed full.

**Soundness has no premise on the term.** `Term.sound` says every term's
calculated type holds of its denotation outright, at a closed stratum whose
checkers combine under `∨` — `S.DecOr` supplies `CertifiableOr` through
`certifiableOr_of_decOr`, `Core.Maps.Formers` — and whose closure
of growth has a certifiable graph. Nothing about the term is assumed: the
typing is calculated from the term's shape, and the shape alone is what
soundness reads.

**The ◆ rule is the best sound rule.** Any rule for ◆ sound on every claim
reports at most `⟨d, g, true⟩` on an input type `⟨d, g, m⟩`, wherever some
monotone claim has exactly the profile `⟨d, g, true⟩` (`once_rule_best`): ◆
cannot be typed any more generously without over-claiming on some claim the
cube realizes. `Effective.Profiles.once_rule_best_computable` reads this at the
computable stratum over the log, where the monotone face is full at every
input.

**A citation owes what its parts owe.** A term that cites earlier terms as
support relies on all of them at once (`Term.all`, their conjunction); the
cited bundle's calculated type is full, so it owes nothing, exactly when
the term's own type is full and every cited part's is too (`all_full`,
through `meet_full`). This is the closing check the domain of
`Evidence.Endures` chooses; at the log's host, a full type denotes an
enduring claim (`Log.Calculus.full_endures`).

## What is cited, and what is ours

Reading a program for the trust it owes by abstract interpretation is
P. Ørbæk's trust analysis (1995, as reported in P. Ørbæk and J. Palsberg,
*Trust in the λ-calculus*, J. Funct. Program. 7(6), 1997, §1), and typing
trust, with a construct that checks it, is Ørbæk and Palsberg's. A grade
joined over a term's parts is a flat coeffect (T. Petricek, D. Orchard and
A. Mycroft, *Coeffects: a calculus of context-dependent computation*, ICFP
2014, §2.4). That the ◆ rule is the best sound rule is the best correct
approximation of abstract interpretation (P. Cousot and R. Cousot, POPL
1979, pp. 269–282), and the typing's incompleteness
(`Log.Calculus.no_exact_profile_rule`) is incompleteness in R. Giacobazzi,
F. Ranzato and F. Scozzari's sense (*Making abstract interpretations
complete*, J. ACM 47(2), 2000). What is ours is the grade's meaning, the
three conditions the type records; soundness against it; the ◆ row; and the
exact presentation at the log (`Log.Calculus.exact_presentation`).
-/

namespace Factoring

universe u

variable {R X : Type}

/-! ## A host, and its terms -/

/-- A host: a type of atoms, their meaning, a calculated type **read off
    each atom's form**, and the host's three soundness theorems for that
    reading. Nothing beyond the atom is declared: `det_sound`, `given_sound`
    and `mono_sound` are the host's one obligation, proved once. -/
structure Host (R X : Type) (G : Growth R) (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) where
  /-- The type of atoms. -/
  A : Type
  /-- Each atom's denotation. -/
  den : A → R → X → Prop
  /-- Each atom's calculated type, read off its form. -/
  kind : A → Profile
  /-- The D bit, where set, is sound. -/
  det_sound : ∀ a, (kind a).det = true → Determined (den a)
  /-- The C bit, where set, is sound. -/
  given_sound : ∀ a, (kind a).given = true → CertifiableGiven S eR eX (den a)
  /-- The M bit, where set, is sound. -/
  mono_sound : ∀ a, (kind a).mono = true → Monotone G (den a)

variable {G : Growth R} {S : Stratum.{u}} {eR : S.Enc R} {eX : S.Enc X}

/-- A term over a host's atoms: the atoms themselves, under `∧`, `∨`, `¬`
    and ◆. -/
inductive Term (H : Host R X G S eR eX) where
  | atom (a : H.A)
  | and (t u : Term H)
  | or (t u : Term H)
  | not (t : Term H)
  | once (t : Term H)

variable {H : Host R X G S eR eX}

/-- The term's denotation: pointwise at `∧`, `∨` and `¬`, ◆ at `once`. -/
def Term.den : Term H → R → X → Prop
  | .atom a => H.den a
  | .and t u => Claim.and t.den u.den
  | .or t u => Claim.or t.den u.den
  | .not t => Claim.not t.den
  | .once t => Factoring.once G t.den

/-- The term's **calculated type**: the atom's own at a leaf, the meet at
    `∧` and `∨`, `Profile.neg` at `¬`, and at ◆ the inner D and C with M
    set — nothing beyond the term's own shape is read. -/
def Term.ty : Term H → Profile
  | .atom a => H.kind a
  | .and t u => t.ty.meet u.ty
  | .or t u => t.ty.meet u.ty
  | .not t => t.ty.neg
  | .once t => ⟨t.ty.det, t.ty.given, true⟩

/-- **Soundness, with no premise on the term.** Every term's calculated type
    holds of its denotation, at a closed stratum whose checkers combine
    under `∨` and whose closure of growth has a certifiable graph: the
    conditions the formers keep (`conditions_stable_formers`), applied at
    each former along the term. -/
theorem Term.sound (hS : S.Closed) (hOr : CertifiableOr S (S.prod eR eX))
    (hG : Certifiable S (S.prod eR eR) (fun p (_ : Unit) => G.star p.1 p.2)) :
    ∀ t : Term H, Profile.Holds eR eX G t.ty t.den := by
  obtain ⟨hAnd, hOr', hNot, hOnceM, hOnceD, hOnceC⟩ :=
    conditions_stable_formers (S := S) (eR := eR) (eX := eX) G
  intro t
  induction t with
  | atom a => exact ⟨H.det_sound a, H.given_sound a, H.mono_sound a⟩
  | and t u ht hu => exact hAnd hS _ _ _ _ ht hu
  | or t u ht hu => exact hOr' hOr _ _ _ _ ht hu
  | not t ht => exact hNot _ _ ht
  | once t ht =>
    exact ⟨fun h => hOnceD t.den (ht.1 h),
      fun h => hOnceC hS hG t.den (ht.2.1 h), fun _ => hOnceM t.den⟩

/-! ## The typing a choice of rules induces -/

/-- The typing a choice of rules induces: the atom types `k` at the leaves,
    and at each former its rule applied to its parts' types. It reads
    nothing but the term's shape. -/
def Term.foldTy (k : H.A → Profile) (rAnd rOr : Profile → Profile → Profile)
    (rNot rOnce : Profile → Profile) : Term H → Profile
  | .atom a => k a
  | .and t u =>
      rAnd (t.foldTy k rAnd rOr rNot rOnce) (u.foldTy k rAnd rOr rNot rOnce)
  | .or t u =>
      rOr (t.foldTy k rAnd rOr rNot rOnce) (u.foldTy k rAnd rOr rNot rOnce)
  | .not t => rNot (t.foldTy k rAnd rOr rNot rOnce)
  | .once t => rOnce (t.foldTy k rAnd rOr rNot rOnce)

/-- **The calculated type is such a typing**: the host's own atom types,
    the meet at `∧` and `∨`, `Profile.neg` at `¬`, and ◆'s rule
    `⟨d, g, m⟩ ↦ ⟨d, g, true⟩`. -/
theorem Term.ty_eq_foldTy (t : Term H) :
    t.ty = t.foldTy H.kind Profile.meet Profile.meet Profile.neg
      (fun p => ⟨p.det, p.given, true⟩) := by
  induction t with
  | atom a => rfl
  | and t u iht ihu => simp only [Term.ty, Term.foldTy, iht, ihu]
  | or t u iht ihu => simp only [Term.ty, Term.foldTy, iht, ihu]
  | not t ih => simp only [Term.ty, Term.foldTy, ih]
  | once t ih => simp only [Term.ty, Term.foldTy, ih]

/-! ## The ∨ hypothesis is necessary -/

/-- The host whose atoms are exactly the claims certifiable given the
    context, each typed with C alone. -/
def certHost (G : Growth R) (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) :
    Host R X G S eR eX where
  A := { φ : R → X → Prop // CertifiableGiven S eR eX φ }
  den := fun a => a.1
  kind := fun _ => ⟨false, true, false⟩
  det_sound := fun _ h => nomatch h
  given_sound := fun a _ => a.2
  mono_sound := fun _ h => nomatch h

/-- **The ∨ hypothesis is necessary.** If the typing is sound at the host
    whose atoms are exactly the claims certifiable given the context, then
    certifiability given the context is closed under `∨` — the row
    `CertifiableOr` supplies to `Term.sound`'s `∨` case, and so the one
    hypothesis `Term.sound` adds beyond closure and a certifiable graph. -/
theorem or_needed
    (hsound : ∀ t : Term (certHost G S eR eX), Profile.Holds eR eX G t.ty t.den)
    {φ ψ : R → X → Prop} (hφ : CertifiableGiven S eR eX φ) (hψ : CertifiableGiven S eR eX ψ) :
    CertifiableGiven S eR eX (Claim.or φ ψ) :=
  (hsound (.or (.atom ⟨φ, hφ⟩) (.atom ⟨ψ, hψ⟩))).2.1 rfl

/-! ## The ◆ rule is the best sound rule -/

/-- **The ◆ rule is best.** Any rule sound for ◆ on every claim satisfies
    `r p ≤ ⟨p.det, p.given, true⟩` wherever some monotone claim has exactly
    that profile (the monotone face is full there): ◆'s own calculated type
    cannot be improved on. The M bit is exact always (`once_monotone`). -/
theorem once_rule_best (r : Profile → Profile)
    (hr : ∀ (p : Profile) (φ : R → X → Prop), Profile.Holds eR eX G p φ →
      Profile.Holds eR eX G (r p) (once G φ))
    (p : Profile) (φ : R → X → Prop) (hm : Monotone G φ)
    (hex : Profile.Exact eR eX G ⟨p.det, p.given, true⟩ φ) :
    Profile.le (r p) ⟨p.det, p.given, true⟩ := by
  obtain ⟨hd, hg, _⟩ := hex
  have hp : Profile.Holds eR eX G p φ := ⟨fun h => hd.mpr h, fun h => hg.mpr h, fun _ => hm⟩
  obtain ⟨rd, rg, _⟩ := hr p φ hp
  rw [once_of_monotone G hm] at rd rg
  exact ⟨fun h => hd.mp (rd h), fun h => hg.mp (rg h), fun _ => rfl⟩

/-! ## A citation owes what its parts owe -/

/-- A part citing earlier parts relies on all of them: their conjunction. -/
def Term.all : List (Term H) → Term H → Term H
  | [], t => t
  | u :: us, t => .and t (Term.all us u)

theorem meet_full (p q : Profile) :
    p.meet q = Profile.full ↔ p = Profile.full ∧ q = Profile.full := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨d, e, f⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- **A citation owes what its parts owe**: the type of `t` together with its
    cited parts is full exactly when every one of their types is full. -/
theorem all_full (t : Term H) : ∀ us : List (Term H),
    (Term.all us t).ty = Profile.full ↔
      t.ty = Profile.full ∧ ∀ u ∈ us, u.ty = Profile.full
  | [] => by simp [Term.all]
  | u :: us => by
      show (t.ty.meet (Term.all us u).ty) = _ ↔ _
      rw [meet_full, all_full u us]
      simp only [List.mem_cons, forall_eq_or_imp]

end Factoring
