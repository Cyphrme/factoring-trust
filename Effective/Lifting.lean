import Effective.NonCertifiable
import Transport.Lifting

/-!
# Effective.Lifting — computable certifiability, invariant on the factoring

`Transport.Lifting`'s `lift` carries a claim `ψ`, settled over one record
alphabet, into a second alphabet through a carrier `embed` and a commitment
`CA`. This module shows that the computable-stratum evidence relation
`TrichotomyComp.ComputableMembership` — generalized here to
`ComputableMembershipOf`, over an arbitrary `Primcodable` alphabet rather than
Core's own `Entry` parameter — is preserved and reflected by that same lift, and that
a claim no computable procedure certifies stays uncertifiable under every
computable injective lift.

## What this module shows

`ComputableMembershipOf` generalizes `TrichotomyComp.ComputableMembership` off
`Entry`; `computableMembershipOf_entry` identifies the two there, so nothing
already proved for `ComputableMembership` is reproved here under a new name.

`computableMembership_lift` is preservation: if `ψ` carries a
computable-membership checker `(W, Chk)`, so does its lift, via the checker
`embed (CA wA) ∈ wB ∧ Chk wA t` over the paired witness `Record EA × W` —
the lift's own carried record `wA`, alongside `ψ`'s witness for it.
`computableMembership_of_lift` is reflection: a checker for the lift
restricts, along `wA ↦ [embed (CA wA)]`, to a checker for `ψ` itself.
`computableMembership_lift_iff` packages both directions as one biconditional,
under the union of the hypotheses each direction needs.

`stuck_lift_not_computableMembership` composes reflection with
`Effective.NonCertifiable.stuckClaim_not_computableMembership`: a claim
already proved to have no computable-membership checker stays without one
under every computable injective lift. `stuck_lift_no_snapshot_scheme` is the
same fact one level up, through `membership_of_lift_snapshot_scheme` rather
than `computableMembership_of_lift`: a snapshot-sound scheme with a
`ComputablePred` verifier for the lifted claim would recover computable
membership for `stuckClaim`'s own projection, so no such scheme exists, over
any commitment with a `Computable` commitment function.
`exists_computable_injective_embed` and `stuck_lift_hypotheses_inhabited`
show every hypothesis both results need — a computable injective carrier, a
computable injective commitment, and a B commitment with a computable
commitment function — is jointly satisfiable, so both results have inhabited
hypotheses.

`lift_snapshot_scheme_iff` states the positive link these stuck results are
the contrapositive of, as the pair of its two halves: over a B commitment
with computable `C`, a computable snapshot-sound scheme for the lifted claim
exists exactly when A's claim has computable membership.
`lift_snapshot_scheme_of_membership` is the forward direction and
`membership_of_lift_snapshot_scheme` the reverse, each built through
`TrichotomyComp.trichotomy_snap_COMP_iff`. The snapshot biconditional at the
computable stratum turns membership-level invariance into scheme-level
invariance.

## Why injectivity and computability are needed, and in which direction

Preservation (`computableMembership_lift`, and at scheme level
`lift_snapshot_scheme_of_membership`) needs `embed` and `CA` **computable**,
not injective: the lift's checker only ever applies them forward, to build
`embed (CA wA)` from a witness `wA` the checker already carries, so nothing
is inverted.

Reflection (`computableMembership_of_lift`, and at scheme level
`membership_of_lift_snapshot_scheme`) needs both **computability** (to build
a checker for `ψ` by composing the lift's checker with the computable map
`wA ↦ [embed (CA wA)]`) and **injectivity** (`Trichotomy.Transport.
lift_single`), against two separate failures. A non-injective `CA` shares
`[embed (CA wA)]`'s commitment with every other A record `CA` maps there; a
non-injective `embed` makes that same entry name other commitments besides
`CA wA`'s. Either failure keeps the restriction from reading back as `ψ wA`
itself: reflection reads A's claim back off a single carried commitment, so
it needs both maps one-to-one, while preservation never inverts anything, so
it needs neither. `computableMembership_lift_iff` and `lift_snapshot_scheme_iff`
therefore each carry the full hypothesis set their two directions ask for,
even though only one direction of each uses the injectivity.

## The standing alphabet hypothesis

`[Denumerable Entry]`, in scope for every result quantifying over
`EonEalm.Record Entry`, is the same hypothesis `Effective.NonCertifiable` stands on:
the alphabet is countably infinite under a computable coding. No result here
strengthens or weakens it.

## What this module does NOT show

No polynomial stratum: every checker here is a bare `ComputablePred`
existence claim, never bounded by a resource measure. The reading- and
scheme-level necessity results for the lift, and chain length past one
further lift, are `Transport.Lifting`'s; neither is restated at this stratum.
-/

namespace Effective.Lifting

open EonEalm
open Trichotomy.Transport

variable {Entry Context : Type} [Nonempty Context] {EA EB CommA : Type}

/-- `ComputableMembership`, over an arbitrary alphabet. -/
def ComputableMembershipOf {E : Type} [Primcodable E] (ψ : Record E → Prop) : Prop :=
  ∃ (W : Type) (_ : Primcodable W) (Chk : Record E → W → Prop),
    ComputablePred (fun p : Record E × W => Chk p.1 p.2) ∧ ∀ w, ψ w ↔ ∃ t, Chk w t

theorem computableMembershipOf_entry [Primcodable Entry] (ψ : EonEalm.Record Entry → Prop) :
    ComputableMembershipOf (E := Entry) ψ ↔ TrichotomyComp.ComputableMembership ψ :=
  Iff.rfl

/-- Lifting preserves computable certifiability. -/
theorem computableMembership_lift [Primcodable EA] [Primcodable EB] [Primcodable CommA]
    (embed : CommA → EB) (hE : Computable embed) (CA : Record EA → CommA)
    (hC : Computable CA) {ψ : Record EA → Prop} (h : ComputableMembershipOf ψ) :
    ComputableMembershipOf (lift embed CA ψ) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  refine ⟨Record EA × W, inferInstance,
    fun wB p => embed (CA p.1) ∈ wB ∧ Chk p.1 p.2, ?_, fun wB => ?_⟩
  · have hMem : PrimrecRel (fun (L : List EB) (b : EB) => ∃ a ∈ L, a = b) :=
      PrimrecRel.exists_mem_list Primrec.eq
    have hMemComp : ComputablePred (fun q : List EB × EB => ∃ a ∈ q.1, a = q.2) :=
      PrimrecPred.computablePred hMem
    have hf : Computable
        (fun p : Record EB × (Record EA × W) => (p.1, embed (CA p.2.1))) :=
      Computable.pair Computable.fst (hE.comp (hC.comp (Computable.fst.comp Computable.snd)))
    have hMemPred : ComputablePred
        (fun p : Record EB × (Record EA × W) => embed (CA p.2.1) ∈ p.1) := by
      have hComp := TrichotomyComp.ComputablePred.comp hMemComp hf
      refine hComp.of_eq (fun p => ?_)
      dsimp only
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hmem
        exact ⟨embed (CA p.2.1), hmem, rfl⟩
    have hChkPred : ComputablePred
        (fun p : Record EB × (Record EA × W) => Chk p.2.1 p.2.2) :=
      TrichotomyComp.ComputablePred.comp hChk Computable.snd
    exact TrichotomyComp.ComputablePred.and hMemPred hChkPred
  · constructor
    · rintro ⟨h, hm, wA, rfl, hψ⟩
      obtain ⟨t, ht⟩ := (hiff wA).1 hψ
      exact ⟨(wA, t), hm, ht⟩
    · rintro ⟨⟨wA, t⟩, hm, ht⟩
      exact ⟨CA wA, hm, wA, rfl, (hiff wA).2 ⟨t, ht⟩⟩

/-- Lifting reflects computable certifiability: it cannot create it. -/
theorem computableMembership_of_lift [Primcodable EA] [Primcodable EB] [Primcodable CommA]
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    {ψ : Record EA → Prop} (h : ComputableMembershipOf (lift embed CA ψ)) :
    ComputableMembershipOf ψ := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  refine ⟨W, hW, fun wA t => Chk [embed (CA wA)] t, ?_, fun wA => ?_⟩
  · have hf : Computable (fun p : Record EA × W => (([embed (CA p.1)] : Record EB), p.2)) :=
      Computable.pair
        (Computable₂.comp Computable.list_cons (hE.comp (hC.comp Computable.fst))
          (Computable.const []))
        Computable.snd
    exact TrichotomyComp.ComputablePred.comp hChk hf
  · rw [← lift_single embed hinjE CA hinjC ψ wA]; exact hiff _

/-- Preservation and reflection together, under injective, computable `embed`
    and `CA`. -/
theorem computableMembership_lift_iff [Primcodable EA] [Primcodable EB] [Primcodable CommA]
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    {ψ : Record EA → Prop} :
    ComputableMembershipOf (lift embed CA ψ) ↔ ComputableMembershipOf ψ :=
  ⟨computableMembership_of_lift embed hE hinjE CA hC hinjC,
    computableMembership_lift embed hE CA hC⟩

/-- Preservation at scheme level needs no injectivity: `computableMembership_lift`
    builds the checker, and `trichotomy_snap_COMP_iff` turns determination plus
    that checker into the scheme. -/
theorem lift_snapshot_scheme_of_membership [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (CA : Record EA → CommA) (hC : Computable CA)
    (ψ : Record EA → Prop) (ΓB : EonEalm.Commitment Entry CommB) (hCB : Computable ΓB.C)
    (h : ComputableMembershipOf ψ) :
    ∃ (S : EonEalm.Scheme ΓB (liftedClaim (Context := Context) embed CA ψ))
        (_ : Primcodable S.Proof),
        EonEalm.SnapshotSound S ∧ ComputablePred (fun p : CommB × S.Proof => S.V p.1 p.2) :=
  (TrichotomyComp.trichotomy_snap_COMP_iff ΓB _ hCB).mpr
    ⟨liftedClaim_determined (Context := Context) embed CA ψ,
      computableMembership_lift embed hE CA hC h⟩

/-- Reflection at scheme level: injectivity is what it needs, for the same
    reason `computableMembership_of_lift` needs it — reading the scheme's
    membership witness back at the single-entry record `[embed (CA wA)]` only
    recovers `ψ wA` when neither `embed` nor `CA` collapses distinct inputs. -/
theorem membership_of_lift_snapshot_scheme [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (ΓB : EonEalm.Commitment Entry CommB) (hCB : Computable ΓB.C)
    (h : ∃ (S : EonEalm.Scheme ΓB (liftedClaim (Context := Context) embed CA ψ))
        (_ : Primcodable S.Proof),
        EonEalm.SnapshotSound S ∧ ComputablePred (fun p : CommB × S.Proof => S.V p.1 p.2)) :
    ComputableMembershipOf ψ := by
  obtain ⟨_, hm⟩ := (TrichotomyComp.trichotomy_snap_COMP_iff ΓB _ hCB).mp h
  exact computableMembership_of_lift embed hE hinjE CA hC hinjC hm

/-- At the computable stratum, a record over Core's alphabet carrying A's commitments
    has a computable snapshot-sound scheme for the lifted claim exactly when A's claim
    has computable membership, as the pair of `lift_snapshot_scheme_of_membership` and
    `membership_of_lift_snapshot_scheme`. The snapshot biconditional at the computable
    stratum turns membership-level invariance into scheme-level invariance. -/
theorem lift_snapshot_scheme_iff [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (ΓB : EonEalm.Commitment Entry CommB) (hCB : Computable ΓB.C) :
    (∃ (S : EonEalm.Scheme ΓB (liftedClaim (Context := Context) embed CA ψ))
        (_ : Primcodable S.Proof),
        EonEalm.SnapshotSound S ∧ ComputablePred (fun p : CommB × S.Proof => S.V p.1 p.2)) ↔
      ComputableMembershipOf ψ :=
  ⟨membership_of_lift_snapshot_scheme embed hE hinjE CA hC hinjC ψ ΓB hCB,
   lift_snapshot_scheme_of_membership embed hE CA hC ψ ΓB hCB⟩

variable [Denumerable Entry]

/-- A claim no computable procedure certifies stays so under every computable,
    injective lift. -/
theorem stuck_lift_not_computableMembership [Primcodable EB] [Primcodable CommA]
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : EonEalm.Record Entry → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w') :
    ¬ ComputableMembershipOf
        (lift (EA := Entry) embed CA
          (EonEalm.determinedProj (Effective.NonCertifiable.stuckClaim Context)
            (Effective.NonCertifiable.stuckClaim_determined Context))) := fun h =>
  Effective.NonCertifiable.stuckClaim_not_computableMembership Context
    (computableMembership_of_lift embed hE hinjE CA hC hinjC h)

/-- Non-vacuity: a computable injective carrier from any `Primcodable` codomain into entries. -/
theorem exists_computable_injective_embed (CommA : Type) [Primcodable CommA] :
    ∃ embed : CommA → Entry, Computable embed ∧ ∀ h h', embed h = embed h' → h = h' := by
  refine ⟨fun h => Denumerable.ofNat Entry (Encodable.encode h), ?_, ?_⟩
  · exact (Computable.ofNat Entry).comp Computable.encode
  · intro h h' heq
    have := congrArg Encodable.encode heq
    simp at this
    exact this

/-- The scheme form: a record over Core's alphabet that carries `stuckClaim`'s
    commitments has no snapshot-sound scheme with a computable verifier for the
    lifted claim, over any computable commitment. -/
theorem stuck_lift_no_snapshot_scheme {CommB : Type} [Primcodable CommA] [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : EonEalm.Record Entry → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ΓB : EonEalm.Commitment Entry CommB) (hCB : Computable ΓB.C) :
    ¬ ∃ (S : EonEalm.Scheme ΓB (liftedClaim (EA := Entry) (Context := Context) embed CA
          (EonEalm.determinedProj (Effective.NonCertifiable.stuckClaim Context)
            (Effective.NonCertifiable.stuckClaim_determined Context))))
        (_ : Primcodable S.Proof),
        EonEalm.SnapshotSound S ∧ ComputablePred (fun p : CommB × S.Proof => S.V p.1 p.2) :=
  fun hS => Effective.NonCertifiable.stuckClaim_not_computableMembership Context
    (membership_of_lift_snapshot_scheme embed hE hinjE CA hC hinjC
      (EonEalm.determinedProj (Effective.NonCertifiable.stuckClaim Context)
        (Effective.NonCertifiable.stuckClaim_determined Context)) ΓB hCB hS)

/-- The hypotheses are jointly satisfiable: the identity commitment on records and the
    coding carrier make every one of them hold, including `stuck_lift_no_snapshot_scheme`'s
    B commitment with a computable commitment function. -/
theorem stuck_lift_hypotheses_inhabited :
    ∃ (embed : EonEalm.Record Entry → Entry) (CA : EonEalm.Record Entry → EonEalm.Record Entry),
      Computable embed ∧ (∀ h h', embed h = embed h' → h = h') ∧
      Computable CA ∧ (∀ w w', CA w = CA w' → w = w') ∧
      ∃ ΓB : EonEalm.Commitment Entry (EonEalm.Record Entry), Computable ΓB.C := by
  obtain ⟨embed, hE, hinj⟩ :=
    exists_computable_injective_embed (Entry := Entry) (EonEalm.Record Entry)
  exact ⟨embed, id, hE, hinj, Computable.id, fun _ _ h => h,
    EonEalm.idCommitment, Computable.id⟩

end Effective.Lifting
