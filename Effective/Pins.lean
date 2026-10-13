import Effective.NonCertifiable

/-!
# Effective.Pins — the voucher's repair is the record pin, anchor by anchor

**Rank: structures (3), the computable stratum.** It reads the maps' exits
(`Core.Maps.Exits`: the repairs, the as-of restriction and uniform pins) and
the halting build (`Effective.NonCertifiable`), and contributes
realizations at the computable stratum: the pin repairs certifiability at
every anchor, and the repair is not uniform. The voucher is the party owed
for certifiability.

The witness and the watcher are repaired by pinning a coordinate of the
claim, and the repair is uniform (`Factoring.UniformPin`): the claim read
over every value of the pinned coordinate at once stays in the class. At the
computable stratum the voucher is repaired by the same record pin, the as-of
restriction to an anchor (`Factoring.asOfAlong`), but not uniformly.

* **The pin repairs certifiability** (`asOf_certifiable`): for every claim
  and every anchor, the as-of restriction is certifiable at the computable
  stratum. The checker is chosen by whether the claim holds at the anchor:
  "the record extends the anchor" (`prefix_certifiable`) when it does, the
  false claim (`false_certifiable`) when it does not.
* **The paper's voucher witness, pinned** (`stuck_pinned`): `stuckClaim` is
  not certifiable, and pinned to any anchor it is certifiable, monotone and
  determined, so it owes nothing there.
* **The pin is not uniform** (`joint_not_certifiable`): read over the anchor
  and the record together, the pinned claim is not certifiable when the
  claim is not, since its diagonal is the claim. Choosing the checker at
  each anchor decides the claim there, and that choice is the voucher's
  judgment.

So the voucher is owed for families of claims, not for any single pinned
instance (`stuck_pinned`, `joint_not_certifiable`). All of it is at the
computable stratum: at the oracle every determined claim is certifiable
(`Factoring.oracle_certifiable_iff`), and every claim here is determined,
so there is nothing to repair.
-/

namespace Effective.Pins

open Factoring Effective Effective.NonCertifiable

variable {Entry : Type} [Denumerable Entry]

/-- "The record extends `w_t`" is certifiable: the certificate is the
    appended suffix. -/
theorem prefix_certifiable (w_t : Record Entry) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun (w : Record Entry) (_ : Unit) => w_t ⊑ w) :=
  ⟨Record Entry, inferInstance, fun w u => w = w_t ++ u,
    (Primrec.eq.comp Primrec.fst
      (Primrec.list_append.comp (Primrec.const w_t) Primrec.snd)).computablePred,
    fun _ _ => Iff.rfl⟩

/-- The false claim is certifiable: no certificate is accepted. -/
theorem false_certifiable :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun (_ : Record Entry) (_ : Unit) => False) :=
  ⟨Unit, inferInstance, fun _ _ => False,
    ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by funext; simp⟩,
    fun _ _ => ⟨False.elim, fun ⟨_, h⟩ => h⟩⟩

/-- **Pinning the record repairs certifiability**, at every anchor, at the
    computable stratum. -/
theorem asOf_certifiable {φ : Claim Entry Unit} (w_t : Record Entry) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
      (asOfAlong (prefixGrowth Entry) w_t φ) := by
  by_cases h : φ w_t ()
  · obtain ⟨W, eW, Chk, hChk, hiff⟩ := prefix_certifiable (Entry := Entry) w_t
    exact ⟨W, eW, Chk, hChk, fun w ξ => by
      cases ξ; exact ⟨fun ⟨hp, _⟩ => (hiff w ()).1 hp, fun hc => ⟨(hiff w ()).2 hc, h⟩⟩⟩
  · obtain ⟨W, eW, Chk, hChk, hiff⟩ := false_certifiable (Entry := Entry)
    exact ⟨W, eW, Chk, hChk, fun w ξ => by
      cases ξ; exact ⟨fun ⟨_, hφ⟩ => absurd hφ h, fun hc => ((hiff w ()).2 hc).elim⟩⟩

/-- **The voucher's witness, pinned.** `stuckClaim` is not certifiable;
    pinned to any anchor, it is certifiable, monotone and determined, so it
    owes nothing at the computable stratum. -/
theorem stuck_pinned (w_t : Record Entry) :
    ¬ Certifiable computable (inferInstance : Primcodable (Record Entry))
        (stuckClaim (Entry := Entry) Unit) ∧
      Certifiable computable (inferInstance : Primcodable (Record Entry))
        (asOfAlong (prefixGrowth Entry) w_t (stuckClaim (Entry := Entry) Unit)) ∧
      Monotone (prefixGrowth Entry)
        (asOfAlong (prefixGrowth Entry) w_t (stuckClaim (Entry := Entry) Unit)) ∧
      Determined (asOfAlong (prefixGrowth Entry) w_t (stuckClaim (Entry := Entry) Unit)) :=
  ⟨stuckClaim_not_certifiable Unit, asOf_certifiable w_t,
    asOfAlong_monotone (fun _ _ _ => ext_trans) w_t _,
    asOfAlong_determined _ (stuckClaim_determined Unit) w_t⟩

/-- **The pin is not uniform.** Read over the anchor and the record
    together, the pinned claim is not certifiable when the claim is not: on
    the diagonal it is the claim. -/
theorem joint_not_certifiable {φ : Claim Entry Unit}
    (hφ : ¬ Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) :
    ¬ Certifiable computable (inferInstance : Primcodable (Record Entry × Record Entry))
      (fun p (_ : Unit) => asOfAlong (prefixGrowth Entry) p.1 φ p.2 ()) := by
  rintro ⟨W, eW, Chk, hChk, hiff⟩
  apply hφ
  refine ⟨W, eW, fun w t => Chk (w, w) t, ?_, fun w ξ => ?_⟩
  · exact computable_closed.dec_comp (f := fun q : Record Entry × W => ((q.1, q.1), q.2)) hChk
      (computable_closed.fn_pair
        (computable_closed.fn_pair computable_closed.fn_fst computable_closed.fn_fst)
        computable_closed.fn_snd)
  · cases ξ
    rw [← hiff (w, w) ()]
    exact ⟨fun h => ⟨ext_refl w, h⟩, fun h => h.2⟩

end Effective.Pins
