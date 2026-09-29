import Core.Factoring

/-!
# Admission — the law of unenforced invariants

Read an admission check as a verifier that holds the record itself: a
checker at a stratum that reads the record being written and a certificate
its proposer supplies (`Sound`, `Permissive`, `Enforceable`). Over any
reflexive growth relation and any stratum, with no closure hypothesis:

* a sound and permissive admission check exists at a stratum iff the claim
  is certifiable there (`enforceable_iff_certifiable`);
* checking once, when the record is admitted, keeps the claim at every
  later record iff it is moreover certifiable and monotone over the growth
  (`writeOnce_iff`) — the same data as `Verifiable` at the identity
  commitment, over the growth relation itself: the identity needs no
  admissibility hypothesis, and the check is an enduring verifier reading
  the record itself;
* where the claim is not certifiable, no admission check is both sound and
  permissive (`not_enforceable_of_not_certifiable`), the direct corollary.
-/

namespace Factoring

open EonEalm (Stratum)

universe u

variable {R X : Type} {S : Stratum.{u}}

/-- An admission check `Chk` is sound for `φ`: it admits no record where `φ`
    fails, in any context. -/
def Sound {W : Type} (Chk : R → W → Prop) (φ : R → X → Prop) : Prop :=
  ∀ w t, Chk w t → ∀ ξ, φ w ξ

/-- An admission check `Chk` is permissive for `φ`: it refuses no record
    where `φ` holds. -/
def Permissive {W : Type} (Chk : R → W → Prop) (φ : R → X → Prop) : Prop :=
  ∀ w ξ, φ w ξ → ∃ t, Chk w t

/-- `φ` is enforceable at `S`: some admission check in `S` is sound and
    permissive. -/
def Enforceable (S : Stratum.{u}) (eR : S.Enc R) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ Sound Chk φ ∧ Permissive Chk φ

/-- **Admission, clause one.** A sound and permissive admission check at `S`
    exists iff `φ` is certifiable at `S` — the same data, rearranged. -/
theorem enforceable_iff_certifiable (eR : S.Enc R) (φ : R → X → Prop) :
    Enforceable S eR φ ↔ Certifiable S eR φ := by
  constructor
  · rintro ⟨W, eW, Chk, hD, hs, hp⟩
    exact ⟨W, eW, Chk, hD, fun w ξ => ⟨hp w ξ, fun ⟨t, ht⟩ => hs w t ht ξ⟩⟩
  · rintro ⟨W, eW, Chk, hD, h⟩
    exact ⟨W, eW, Chk, hD, fun w t ht ξ => (h w ξ).mpr ⟨t, ht⟩, fun w ξ hφ => (h w ξ).mp hφ⟩

/-- **Admission, clause two.** A single admission check — one that admits
    every `φ`-record, and whose admission keeps `φ` at every later record
    with no further check — exists in `S` iff `φ` is certifiable at `S` and
    monotone over `G`: `Verifiable` at the identity commitment, over `G`
    itself, at every stratum. -/
theorem writeOnce_iff (G : Growth R) (eR : S.Enc R) (φ : R → X → Prop) :
    Verifiable S eR id G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  constructor
  · intro h
    refine ⟨?_, h.monotone⟩
    obtain ⟨P, eP, V, hD, hc, hs⟩ := h
    exact ⟨P, eP, V, hD, fun w ξ => ⟨hc w ξ, fun ⟨t, ht⟩ => hs w t ht w ξ (G.refl w)⟩⟩
  · rintro ⟨⟨W, eW, Chk, hD, h⟩, hm⟩
    exact ⟨W, eW, Chk, hD, fun w ξ hφ => (h w ξ).mp hφ,
      fun w t ht w' ξ hg => hm w w' ξ ((h w ξ).mpr ⟨t, ht⟩) hg⟩

/-- **Admission's scope clause.** Where `φ` is not certifiable at `S`, no
    admission check at `S` is both sound and permissive — the contrapositive
    of `enforceable_iff_certifiable`. -/
theorem not_enforceable_of_not_certifiable (eR : S.Enc R) (φ : R → X → Prop)
    (h : ¬ Certifiable S eR φ) : ¬ Enforceable S eR φ :=
  fun he => h ((enforceable_iff_certifiable eR φ).mp he)

end Factoring
