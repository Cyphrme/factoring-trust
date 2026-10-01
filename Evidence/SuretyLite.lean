import Evidence.Partition
import Evidence.Realization

/-!
# Evidence.SuretyLite — the surety ceiling, a deliberately light witness

A domain of the artifact instance: an abstract, vouch-shaped
source-establishment predicate. `surety_ceiling` exercises the verifiable
case (a closure that reaches `StandsOnSeeds`) and the determination failure through
the gate (`bindingClaim` is not record-determined, so it admits no
snapshot-sound scheme), together with the trust owed at the seeds: no scheme discharges
a genesis seed, and every seed stays on the open surface. It does not
exercise the monotonicity or certifiability failures; the certifiability
failure's witnesses are the divergence claims of `Effective.NonCertifiable`.

The trust owed at the seeds, at the build domain, is the **surety ceiling**. This
instance is deliberately light: no format or parse
gates, no corroboration quorum, no generator or Rice–Shapiro tightness
result. The full build-domain treatment is a follow-up paper, cited and not
reproduced here.

`LitePayload` has exactly three fields, `declaredClass`, `wellFormed` and
`closureModeOk`, and leaves both gates uninterpreted: giving them a concrete
format, parse or reproducibility reading belongs to the follow-up treatment,
not to this witness.
-/

namespace Evidence.SuretyLite

open Factoring Log
open Evidence

variable {Entry Context : Type}

variable (ClassName : Type) [DecidableEq ClassName]

/-- The surety-lite payload — one `Label` field plus two opaque wellFormed-shaped
    `Bool`s, and that is the whole mechanical content. `wellFormed`/
    `closureModeOk` are left uninterpreted: the follow-up paper is where
    they get a concrete format/parse/reproducibility reading. -/
structure LitePayload where
  declaredClass : ClassName
  wellFormed : Bool
  closureModeOk : Bool

variable {ClassName}

def wellFormed (p : LitePayload ClassName) : Bool := p.wellFormed

def labelOf (p : LitePayload ClassName) : ClassName := p.declaredClass

def closureOk (p : LitePayload ClassName) : Bool := p.closureModeOk

variable {Signer : Type}

/-! Instance-local abbreviations — collapsing the three fixed domain
    functions at every call site. -/

abbrev classifyI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (m : Node (LitePayload ClassName)) : Bucket :=
  Evidence.classify wellFormed labelOf closureOk P σ m

abbrev openSurfaceI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (as : List (Node (LitePayload ClassName))) : List (Node (LitePayload ClassName)) :=
  Evidence.openSurface wellFormed labelOf closureOk P σ as

abbrev basisI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (as : List (Node (LitePayload ClassName))) : EvidenceRecord Signer ClassName :=
  Evidence.basis wellFormed labelOf closureOk P σ as

abbrev StandsOnSeedsI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (as : List (Node (LitePayload ClassName))) : Prop :=
  Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as

/-! ## The binding claim -/

variable (Genuine : Record Entry → Context → Prop)

/-- Genuineness as an `Factoring.Claim`: `w` is the committed source bytes,
    `ξ` is the unrecorded authorship/provenance context they were actually
    produced under. -/
def bindingClaim : Claim Entry Context := fun w ξ => Genuine w ξ

/-! `hfiber : ¬ Determined (bindingClaim Genuine)` — a **modeling
hypothesis, never a theorem**: carried explicitly on every theorem that
needs it, never proved here, never a fresh axiom. -/

/-! ## Seeds -/

/-- The toolchain genesis seed. -/
abbrev genesisSeed : Node (LitePayload ClassName) := Node.ground 0 true

/-- **`suretyRealization`** — the surety-lite domain's `RecordRealization`,
    CONSTRUCTED, not assumed: `Evidence.countRealization`, scoped to
    whichever `a` the caller supplies, over this instance's abstract
    `Entry`. It is content-neutral and unconditional, and claims no more than
    `LitePayload` supports. A realization that carries the parts exists too
    (`Evidence.linRealization`), but its entries are the parts themselves,
    which fixes `Entry` to the node type; this instance keeps `Entry`
    abstract, and its trust owed at the seeds needs no more than the count. -/
def suretyRealization (e0 : Entry) (a : Node (LitePayload ClassName)) :
    Evidence.RecordRealization (LitePayload ClassName) Entry a :=
  Evidence.countRealization e0 a

/-- **`surety_ceiling`** — the surety ceiling: the gate and the trust owed at the seeds
    at this domain, under the domain's own `hfiber`, over the constructed
    `suretyRealization`, with the verifiable case beside them. No
    snapshot-sound scheme exists for `bindingClaim Genuine`: the
    determination failure, through the gate. For every scheme
    `S : Scheme oracle () Γ.C (bindingClaim Genuine)`, every genesis seed in `a`'s
    closure is undischargeable by `S` and stays on the open surface
    regardless (`Evidence.seeds_undischargeable_and_open`). And under
    `StandsOnSeeds`, every non-seed member is `derived` and carries, in the
    assumption basis, both a corroboration and a vouch for its own `id`
    (`Evidence.standsOnSeeds_carries_both_species`): the verifiable case. -/
theorem surety_ceiling {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Genuine : Record Entry → Context → Prop) (hfiber : ¬ Factoring.Determined (bindingClaim Genuine))
    (e0 : Entry) (a : Node (LitePayload ClassName))
    (P : Policy Signer) (σ : EvidenceRecord Signer ClassName) :
    ¬ Factoring.Verifiable oracle () Γ.C Eq (bindingClaim Genuine) ∧
    (∀ S : Scheme oracle () Γ.C (bindingClaim Genuine), ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Evidence.Discharges Γ.C (bindingClaim Genuine) (suretyRealization e0 a) S m ∧
        m ∈ openSurfaceI P σ [a]) ∧
    (StandsOnSeedsI P σ [a] → ∀ m ∈ depclosure a, m.seed? = false →
      ∃ i payload inputs, m = .derived i payload inputs ∧
        (∃ s, Item.corroboration (Label := ClassName) s i ∈ basisI P σ [a]) ∧
        (∃ s, Item.vouch s i (labelOf payload) ∈ basisI P σ [a])) :=
  ⟨determination_gate hfiber,
    fun S m hmem hseed =>
      let h := seeds_undischargeable_and_open Γ.C (bindingClaim Genuine) hfiber [a]
        wellFormed labelOf closureOk P σ S m (parts_singleton a ▸ hmem) hseed
      ⟨fun hd => h.1 hd.1, h.2⟩,
    fun h m hm => standsOnSeeds_carries_both_species wellFormed labelOf closureOk P σ [a] h m
      (parts_singleton a ▸ hm)⟩

/-! ## The four non-vacuity witnesses (concrete `Unit` types) -/

section Nonvacuity

/-- The single concrete artifact every witness below reuses. -/
def p0 : LitePayload Unit := ⟨(), true, true⟩

def policyAll : Policy Unit := ⟨fun _ => true, fun _ => true⟩

def snapClosing (i : Nat) : EvidenceRecord Unit Unit := [.vouch () i (), .corroboration () i]

/-- **A closed artifact**: `σ` supplies one admitted vouch and one
    admitted corroboration targeting it. -/
theorem w1_closed_artifact :
    classifyI policyAll (snapClosing 1) (Node.derived 1 p0 []) = .closed := by
  simp [classifyI, Evidence.classify, established, corroborated, wellFormed, labelOf, closureOk,
    policyAll, snapClosing, p0, Node.id]

/-- **Base-bounded `StandsOnSeeds`**: a single artifact closing directly onto
    the genesis seed. -/
theorem w2_base_bounded_standsOnSeeds :
    StandsOnSeedsI policyAll (snapClosing 1) [Node.derived 1 p0 [genesisSeed (ClassName := Unit)]] := by
  apply (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk policyAll (snapClosing 1)
    [Node.derived 1 p0 [genesisSeed (ClassName := Unit)]]).mpr
  intro m hmem hnotseed
  have hlist : depclosure (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) =
      [Node.derived 1 p0 [genesisSeed (ClassName := Unit)], genesisSeed (ClassName := Unit)] := by
    rw [depclosure]; simp [genesisSeed, depclosure]
  rw [parts_singleton, hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Evidence.classify, established, corroborated, wellFormed, labelOf, closureOk,
      policyAll, snapClosing, p0, Node.id, genesisSeed, Node.seed?]
  · simp [Node.seed?] at hnotseed

/-- **Defeated `StandsOnSeeds`**: the same shape, an empty snapshot —
    `anonymous` — defeats `StandsOnSeeds` via `unclosed_member_defeats_standsOnSeeds`. -/
theorem w3_defeated_standsOnSeeds :
    ¬ StandsOnSeedsI policyAll ([] : EvidenceRecord Unit Unit)
      [Node.derived 1 p0 [genesisSeed (ClassName := Unit)]] := by
  apply unclosed_member_defeats_standsOnSeeds wellFormed labelOf closureOk policyAll ([] : EvidenceRecord Unit Unit)
    [Node.derived 1 p0 [genesisSeed (ClassName := Unit)]] (Node.derived 1 p0
      [genesisSeed (ClassName := Unit)])
  · exact root_mem_parts List.mem_cons_self
  · rfl
  · simp [Evidence.classify, established, wellFormed, labelOf]

/-- **`no_vouchers_no_standsOnSeeds`, instantiated**: a policy admitting no
    vouchers forbids `StandsOnSeeds` at a concrete non-seed artifact. -/
theorem w4_no_vouchers_no_standsOnSeeds :
    ¬ StandsOnSeedsI (ClassName := Unit) ⟨fun _ => true, fun _ => false⟩
      ([] : EvidenceRecord Unit Unit) [Node.derived 1 p0 []] :=
  no_vouchers_no_standsOnSeeds wellFormed labelOf closureOk ⟨fun _ => true, fun _ => false⟩
    ([] : EvidenceRecord Unit Unit) (fun _ => rfl) [Node.derived 1 p0 []] (Node.derived 1 p0 [])
    (root_mem_parts List.mem_cons_self) rfl

end Nonvacuity

end Evidence.SuretyLite
