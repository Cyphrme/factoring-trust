import Effective.NonCertifiable
import Core

/-!
# Effective.Lifting — computable certifiability, invariant on the factoring

**Rank: structures (3), the computable stratum.** It reads the maps' Image
(`Core.Maps.Image`: the lift as an existential image, read by a verifier
exactly when it is complete and image-sound) and the halting build of
`Effective.NonCertifiable`, and contributes Image at the computable stratum:
the realization that computable certifiability is preserved and reflected by
the lift (`lift_snapshot_scheme_iff`), with a necessity half, a claim no
checker certifies stays so under every computable injective lift
(`stuck_lift_not_certifiable`).

`Core.Maps.Image`'s `lift` carries a claim `ψ`, settled over one record
alphabet, into a second alphabet through a carrier `embed` and a commitment
`CA`. This module shows that computable certifiability, over any `Primcodable`
alphabet, is preserved and reflected by that same lift, and that a claim no
computable procedure certifies stays uncertifiable under every computable
injective lift. A record predicate enters certifiability as the claim that
reads it at every context, `fun w (_ : X) => ψ w`.

## What this module shows

`certifiable_lift` is preservation: if a computable checker `(W, Chk)`
decides `ψ`, one decides its lift, via the checker
`embed (CA wA) ∈ wB ∧ Chk wA t` over the paired witness `Record EA × W` —
the lift's own carried record `wA`, alongside `ψ`'s witness for it.
`certifiable_of_lift` is reflection: a checker for the lift restricts, along
`wA ↦ [embed (CA wA)]`, to a checker for `ψ` itself. `certifiable_lift_iff`
packages both directions as one biconditional, under the union of the
hypotheses each direction needs.

`stuck_lift_not_certifiable` composes reflection with
`Effective.NonCertifiable.stuckClaim_not_certifiable`: a claim already proved
to have no computable checker stays without one under every computable
injective lift. `stuck_lift_no_snapshot_scheme` is the same fact one level
up, through `certifiable_of_lift_snapshot_scheme` rather than
`certifiable_of_lift`: a snapshot-sound scheme with a `ComputablePred`
verifier for the lifted claim would recover computable certifiability for
`stuckClaim`, so no such scheme exists, over any commitment with a
`Computable` commitment function. `exists_computable_injective_embed` and
`stuck_lift_hypotheses_inhabited` show every hypothesis both results need — a
computable injective carrier, a computable injective commitment, and a B
commitment with a computable commitment function — is jointly satisfiable, so
both results have inhabited hypotheses.

`lift_snapshot_scheme_iff` states the positive link these stuck results are
the contrapositive of, as the pair of its two halves: over a B commitment
with computable `C`, a computable snapshot-sound scheme for the lifted claim
exists whenever A's claim is computably certifiable, and, for an injective
carrier and commitment, only then.
`lift_snapshot_scheme_of_certifiable` is the forward direction and
`certifiable_of_lift_snapshot_scheme` the reverse, each built through
`Factoring.snapshot` at the computable stratum, which turns claim-level
invariance into verifier-level invariance.

## Why injectivity and computability are needed, and in which direction

Preservation (`certifiable_lift`, and at scheme level
`lift_snapshot_scheme_of_certifiable`) needs `embed` and `CA` **computable**,
not injective: the lift's checker only ever applies them forward, to build
`embed (CA wA)` from a witness `wA` the checker already carries, so nothing
is inverted.

Reflection (`certifiable_of_lift`, and at scheme level
`certifiable_of_lift_snapshot_scheme`) needs both **computability** (to build
a checker for `ψ` by composing the lift's checker with the computable map
`wA ↦ [embed (CA wA)]`) and **injectivity** (`Factoring.lift_single`),
against two separate failures. A non-injective `CA` shares
`[embed (CA wA)]`'s commitment with every other A record `CA` maps there; a
non-injective `embed` makes that same entry name other commitments besides
`CA wA`'s. Either failure keeps the restriction from reading back as `ψ wA`
itself: reflection reads A's claim back off a single carried commitment, so
it needs both maps one-to-one, while preservation never inverts anything, so
it needs neither. `certifiable_lift_iff` carries the full hypothesis set its
two directions ask for, though only one direction uses the injectivity;
`lift_snapshot_scheme_iff` asks for injectivity on its reverse half only.

## The standing alphabet hypothesis

`[Denumerable Entry]`, in scope for every result quantifying over
`Factoring.Record Entry`, is the same hypothesis `Effective.NonCertifiable` stands on:
the alphabet is countably infinite under a computable coding. No result here
strengthens or weakens it.

## What this module does NOT show

No polynomial stratum: every checker here is a bare `ComputablePred`
existence claim, never bounded by a resource measure. The reading- and
scheme-level necessity results for the lift, and chain length past one
further lift, are `Core.Maps.Image`'s; neither is restated at this stratum.
-/

namespace Effective.Lifting

open Factoring
open Effective (computable)

variable {Entry Context : Type} {EA EB CommA : Type}

/-- Lifting preserves computable certifiability. -/
theorem certifiable_lift [Primcodable EA] [Primcodable EB] [Primcodable CommA] {X : Type}
    (embed : CommA → EB) (hE : Computable embed) (CA : Record EA → CommA)
    (hC : Computable CA) {ψ : Record EA → Prop}
    (h : Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
      (fun wA (_ : X) => ψ wA)) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record EB))
      (fun wB (_ : X) => lift embed CA ψ wB) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  refine ⟨Record EA × W, inferInstance,
    fun wB p => embed (CA p.1) ∈ wB ∧ Chk p.1 p.2, ?_, fun wB ξ => ?_⟩
  · have hMem : PrimrecRel (fun (L : List EB) (b : EB) => ∃ a ∈ L, a = b) :=
      PrimrecRel.exists_mem_list Primrec.eq
    have hMemComp : ComputablePred (fun q : List EB × EB => ∃ a ∈ q.1, a = q.2) :=
      PrimrecPred.computablePred hMem
    have hf : Computable
        (fun p : Record EB × (Record EA × W) => (p.1, embed (CA p.2.1))) :=
      Computable.pair Computable.fst (hE.comp (hC.comp (Computable.fst.comp Computable.snd)))
    have hMemPred : ComputablePred
        (fun p : Record EB × (Record EA × W) => embed (CA p.2.1) ∈ p.1) := by
      have hComp := Effective.ComputablePred.comp hMemComp hf
      refine hComp.of_eq (fun p => ?_)
      dsimp only
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hmem
        exact ⟨embed (CA p.2.1), hmem, rfl⟩
    have hChkPred : ComputablePred
        (fun p : Record EB × (Record EA × W) => Chk p.2.1 p.2.2) :=
      Effective.ComputablePred.comp hChk Computable.snd
    exact Effective.ComputablePred.and hMemPred hChkPred
  · constructor
    · rintro ⟨wA, ⟨h, hm, rfl⟩, hψ⟩
      obtain ⟨t, ht⟩ := (hiff wA ξ).1 hψ
      exact ⟨(wA, t), hm, ht⟩
    · rintro ⟨⟨wA, t⟩, hm, ht⟩
      exact ⟨wA, ⟨CA wA, hm, rfl⟩, (hiff wA ξ).2 ⟨t, ht⟩⟩

/-- Lifting reflects computable certifiability: it cannot create it. -/
theorem certifiable_of_lift [Primcodable EA] [Primcodable EB] [Primcodable CommA] {X : Type}
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    {ψ : Record EA → Prop}
    (h : Factoring.Certifiable computable (inferInstance : Primcodable (Record EB))
      (fun wB (_ : X) => lift embed CA ψ wB)) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
      (fun wA (_ : X) => ψ wA) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  refine ⟨W, hW, fun wA t => Chk [embed (CA wA)] t, ?_, fun wA ξ => ?_⟩
  · have hf : Computable (fun p : Record EA × W => (([embed (CA p.1)] : Record EB), p.2)) :=
      Computable.pair
        (Computable₂.comp Computable.list_cons (hE.comp (hC.comp Computable.fst))
          (Computable.const []))
        Computable.snd
    exact Effective.ComputablePred.comp hChk hf
  · show ψ wA ↔ ∃ t, Chk [embed (CA wA)] t
    rw [← lift_single embed hinjE CA hinjC ψ wA]; exact hiff _ ξ

/-- Preservation and reflection together, under injective, computable `embed`
    and `CA`. -/
theorem certifiable_lift_iff [Primcodable EA] [Primcodable EB] [Primcodable CommA] {X : Type}
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    {ψ : Record EA → Prop} :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record EB))
        (fun wB (_ : X) => lift embed CA ψ wB) ↔
      Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
        (fun wA (_ : X) => ψ wA) :=
  ⟨certifiable_of_lift embed hE hinjE CA hC hinjC, certifiable_lift embed hE CA hC⟩

/-- Preservation at scheme level needs no injectivity: `certifiable_lift`
    builds the checker, and `Factoring.snapshot` at the computable stratum
    turns it into the verifier. -/
theorem lift_snapshot_scheme_of_certifiable [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (CA : Record EA → CommA) (hC : Computable CA)
    (ψ : Record EA → Prop) (ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) CommB) (hCB : Computable ΓB.C)
    (h : Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
      (fun wA (_ : Context) => ψ wA)) :
    Factoring.Verifiable computable (inferInstance : Primcodable CommB) ΓB.C Eq
      (liftedClaim (Context := Context) embed CA ψ) :=
  (Factoring.snapshot computable_closed ΓB.C
    ((Factoring.cohesive_discrete_iff_binding _).mpr
      (Factoring.prefix_commitment_binds ΓB)) hCB
    (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq CommB))) _).mpr
    (certifiable_lift embed hE CA hC h)

/-- Reflection at scheme level: injectivity is what it needs, for the same
    reason `certifiable_of_lift` needs it — reading the scheme's checker
    witness back at the single-entry record `[embed (CA wA)]` only recovers
    `ψ wA` when neither `embed` nor `CA` collapses distinct inputs. -/
theorem certifiable_of_lift_snapshot_scheme [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) CommB) (hCB : Computable ΓB.C)
    (h : Factoring.Verifiable computable (inferInstance : Primcodable CommB) ΓB.C Eq
      (liftedClaim (Context := Context) embed CA ψ)) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
      (fun wA (_ : Context) => ψ wA) :=
  certifiable_of_lift embed hE hinjE CA hC hinjC
    ((Factoring.snapshot computable_closed ΓB.C
      ((Factoring.cohesive_discrete_iff_binding _).mpr
        (Factoring.prefix_commitment_binds ΓB)) hCB
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq CommB))) _).mp h)

/-- At the computable stratum, a record over Core's alphabet carrying A's
    commitments has a computable snapshot-sound scheme for the lifted claim
    whenever A's claim is computably certifiable, and, when the carrier and
    A's commitment are injective, only then. The forward half needs no
    injectivity; the reverse half needs both maps one-to-one. -/
theorem lift_snapshot_scheme_iff [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (CA : Record EA → CommA) (hC : Computable CA)
    (ψ : Record EA → Prop) (ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) CommB) (hCB : Computable ΓB.C) :
    (Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
        (fun wA (_ : Context) => ψ wA) →
      Factoring.Verifiable computable (inferInstance : Primcodable CommB) ΓB.C Eq
        (liftedClaim (Context := Context) embed CA ψ)) ∧
    ((∀ h h', embed h = embed h' → h = h') → (∀ w w', CA w = CA w' → w = w') →
      Factoring.Verifiable computable (inferInstance : Primcodable CommB) ΓB.C Eq
        (liftedClaim (Context := Context) embed CA ψ) →
      Factoring.Certifiable computable (inferInstance : Primcodable (Record EA))
        (fun wA (_ : Context) => ψ wA)) :=
  ⟨lift_snapshot_scheme_of_certifiable embed hE CA hC ψ ΓB hCB,
    fun hinjE hinjC => certifiable_of_lift_snapshot_scheme embed hE hinjE CA hC hinjC ψ ΓB hCB⟩

variable [Nonempty Context] [Denumerable Entry]

/-- A claim no computable procedure certifies stays so under every computable,
    injective lift. -/
theorem stuck_lift_not_certifiable [Primcodable EB] [Primcodable CommA]
    (embed : CommA → EB) (hE : Computable embed) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Factoring.Record Entry → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w') :
    ¬ Factoring.Certifiable computable (inferInstance : Primcodable (Record EB))
        (fun wB (_ : Context) => lift (EA := Entry) embed CA
          (Factoring.determinedProj (Effective.NonCertifiable.stuckClaim Context)
            (Effective.NonCertifiable.stuckClaim_determined Context)) wB) := fun h =>
  Effective.NonCertifiable.stuckClaim_not_certifiable Context
    (certifiable_of_lift embed hE hinjE CA hC hinjC h)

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
    (CA : Factoring.Record Entry → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) CommB) (hCB : Computable ΓB.C) :
    ¬ Factoring.Verifiable computable (inferInstance : Primcodable CommB) ΓB.C Eq
        (liftedClaim (EA := Entry) (Context := Context) embed CA
          (Factoring.determinedProj (Effective.NonCertifiable.stuckClaim Context)
            (Effective.NonCertifiable.stuckClaim_determined Context))) :=
  fun hS => Effective.NonCertifiable.stuckClaim_not_certifiable Context
    (certifiable_of_lift_snapshot_scheme embed hE hinjE CA hC hinjC
      (Factoring.determinedProj (Effective.NonCertifiable.stuckClaim Context)
        (Effective.NonCertifiable.stuckClaim_determined Context)) ΓB hCB hS)

/-- The hypotheses are jointly satisfiable: the identity commitment on records and the
    coding carrier make every one of them hold, including `stuck_lift_no_snapshot_scheme`'s
    B commitment with a computable commitment function. -/
theorem stuck_lift_hypotheses_inhabited :
    ∃ (embed : Factoring.Record Entry → Entry) (CA : Factoring.Record Entry → Factoring.Record Entry),
      Computable embed ∧ (∀ h h', embed h = embed h' → h = h') ∧
      Computable CA ∧ (∀ w w', CA w = CA w' → w = w') ∧
      ∃ ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) (Factoring.Record Entry), Computable ΓB.C := by
  obtain ⟨embed, hE, hinj⟩ :=
    exists_computable_injective_embed (Entry := Entry) (Factoring.Record Entry)
  exact ⟨embed, id, hE, hinj, Computable.id, fun _ _ h => h,
    Log.idCommitment, Computable.id⟩

end Effective.Lifting

open Factoring

/-! ## An instance at `Entry := ℕ` -/

/-- `lift_snapshot_scheme_iff`'s forward half: A's claim "entry 3 is in the
    record", lifted along the computable carrier `Encodable.encode` over the
    identity commitment, has a snapshot verifier with a computable check. -/
example :
    Factoring.Verifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
      (Log.idCommitment (Entry := ℕ)).C Eq
      (Factoring.liftedClaim (Context := Bool)
        (Encodable.encode : Record ℕ → ℕ) (id : Record ℕ → Record ℕ)
        (Factoring.determinedProj (Factoring.present (Entry := ℕ) Bool 3)
          (Factoring.present_determined 3))) :=
  (Effective.Lifting.lift_snapshot_scheme_iff (Context := Bool)
      (Encodable.encode : Record ℕ → ℕ) Computable.encode
      (id : Record ℕ → Record ℕ) Computable.id
      (Factoring.determinedProj (Factoring.present (Entry := ℕ) Bool 3)
        (Factoring.present_determined 3))
      (Log.idCommitment (Entry := ℕ)) Computable.id).1
    (Effective.present_certifiable (Entry := ℕ) Bool 3)
