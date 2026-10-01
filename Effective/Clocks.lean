import Effective.NoBestRepair
import Effective.NonCertifiable

/-!
# Effective.Clocks — machine time is not record time

Monotonicity is a matter of record time: a claim that holds for good holds
at every later record, and an intersection of such claims is again one.
Certifiability is a matter of machine time, and an intersection of
certifiable claims need not be certifiable. Over an alphabet that names
programs, the `c`-th member (`member`) says "if the record is the one entry
naming program `c`, that program diverges". Each member is certifiable
(`member_certifiable`): classically it is either the true claim or "the
record is not this one", both decidable. Their intersection is not
(`iInter_member_not_certifiable`): on one-entry records it is divergence,
the complement of the halting set.
-/

namespace Effective.Clocks

open Factoring Effective Effective.NonCertifiable

variable {Entry : Type} [Denumerable Entry]

/-- The `c`-th member: if the record is the one entry naming program `c`,
    that program diverges. -/
def member (c : Nat.Partrec.Code) : Claim Entry Unit :=
  fun w _ => w = [codeEntry c] → Diverges (codeEntry (Entry := Entry) c)

/-- Every member is certifiable: it is the true claim when the program
    diverges, and "the record is not this one" when it halts. -/
theorem member_certifiable (c : Nat.Partrec.Code) :
    Certifiable computable (inferInstance : Primcodable (Record Entry)) (member (Entry := Entry) c) := by
  by_cases hd : Diverges (codeEntry (Entry := Entry) c)
  · exact ⟨Unit, inferInstance, fun _ _ => True,
      ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext; simp⟩,
      fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ _ => hd⟩⟩
  · obtain ⟨W, eW, Chk, hChk, hiff⟩ :=
      Effective.NoBestRepair.ne_certifiable (R := Record Entry) [codeEntry c]
    exact ⟨W, eW, Chk, hChk, fun w ξ =>
      ⟨fun h => (hiff w ξ).1 fun he => hd (h he), fun h he => absurd he ((hiff w ξ).2 h)⟩⟩

/-- **The intersection of the members is not certifiable**: on one-entry
    records it is divergence, the complement of the halting set. -/
theorem iInter_member_not_certifiable :
    ¬ Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w ξ => ∀ c, member (Entry := Entry) c w ξ) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq (rePred_comp (certifiable_rePred h ()) singletonRecord_computable)
    fun c => ?_
  have hinj : ∀ c c' : Nat.Partrec.Code, codeEntry (Entry := Entry) c = codeEntry c' → c = c' :=
    fun c c' he => by
      have := congrArg (entryCode (Entry := Entry)) he
      rwa [entryCode_codeEntry, entryCode_codeEntry] at this
  constructor
  · intro hall
    have := hall c rfl
    simpa [Diverges, entryCode_codeEntry] using this
  · intro hdiv c' he
    have : c = c' := hinj _ _ (List.cons.inj he).1
    subst this
    simpa [Diverges, entryCode_codeEntry] using hdiv

end Effective.Clocks
