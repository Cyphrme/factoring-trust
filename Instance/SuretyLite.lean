import Ceiling

/-!
# Instance.SuretyLite — the surety ceiling, a deliberately light second witness

The second generality witness beside `Instance.Identity`: an abstract,
vouch-shaped source-establishment predicate. `surety_ceiling` instantiates
the general verification ceiling at this domain and exercises the
verifiable case (a closure that reaches `Total`) and the determination
failure through the gate (`bindingClaim` is not record-determined, so it
admits no snapshot-sound scheme), together with the ceiling's seed facts:
no scheme discharges a genesis seed, and every seed stays on the trust
surface. `Instance.Identity` exercises the verifiable case, the
determination failure, and the monotonicity failure. Neither instance
exercises the certifiability failure; its witnesses are the divergence
claims of `Effective.NonCertifiable`.

The general verification ceiling instantiated to the build domain is the
**surety ceiling**. This instance is deliberately light: no format or parse
gates, no corroboration quorum, no generator or Rice–Shapiro tightness
result. The full build-domain treatment is a follow-up paper, cited and not
reproduced here.

`LitePayload` has exactly three fields, `declaredClass`, `gateOk` and
`closureModeOk`, and leaves both gates uninterpreted: giving them a concrete
format, parse or reproducibility reading belongs to the follow-up treatment,
not to this witness.
-/

namespace Instance.SuretyLite

open EonEalm
open Ceiling

variable {Entry Context : Type}

variable (ClassName : Type) [DecidableEq ClassName]

/-- The surety-lite payload — one `Tag` field plus two opaque gate-shaped
    `Bool`s, and that is the whole mechanical content. `gateOk`/
    `closureModeOk` are left uninterpreted: the follow-up paper is where
    they get a concrete format/parse/reproducibility reading. -/
structure LitePayload where
  declaredClass : ClassName
  gateOk : Bool
  closureModeOk : Bool

variable {ClassName}

def gate (p : LitePayload ClassName) : Bool := p.gateOk

def tagOf (p : LitePayload ClassName) : ClassName := p.declaredClass

def closureOk (p : LitePayload ClassName) : Bool := p.closureModeOk

variable {Signer : Type}

/-! Instance-local abbreviations, the same idiom `Instance.Identity` uses. -/

abbrev classifyI (P : Policy Signer) (σ : Snapshot Signer ClassName)
    (m : Node (LitePayload ClassName)) : Bucket :=
  Ceiling.classify gate tagOf closureOk P σ m

abbrev trustSurfaceI (P : Policy Signer) (σ : Snapshot Signer ClassName)
    (a : Node (LitePayload ClassName)) : List (Node (LitePayload ClassName)) :=
  Ceiling.trustSurface gate tagOf closureOk P σ a

abbrev basisI (P : Policy Signer) (σ : Snapshot Signer ClassName)
    (a : Node (LitePayload ClassName)) : Snapshot Signer ClassName :=
  Ceiling.basis gate tagOf closureOk P σ a

abbrev TotalI (P : Policy Signer) (σ : Snapshot Signer ClassName)
    (a : Node (LitePayload ClassName)) : Prop :=
  Ceiling.Total gate tagOf closureOk P σ a

/-! ## The binding claim -/

variable (Genuine : Record Entry → Context → Prop)

/-- Genuineness as an `EonEalm.Claim`: `w` is the committed source bytes,
    `ξ` is the unrecorded authorship/provenance context they were actually
    produced under. -/
def bindingClaim : Claim Entry Context := fun w ξ => Genuine w ξ

/-! `hfiber : ¬ Determined (bindingClaim Genuine)` — a **modeling
hypothesis, never a theorem**, the same discipline `Instance.Identity` uses:
carried explicitly on every theorem that needs it, never proved here, never a
fresh axiom. -/

/-! ## Seeds -/

/-- The toolchain genesis seed. -/
abbrev genesisSeed : Node (LitePayload ClassName) := Node.ground 0 true

/-- **`suretyRealization`** — the surety-lite domain's `RecordRealization`,
    CONSTRUCTED, not assumed: `Ceiling.countRealization`, scoped to
    whichever `a` the caller supplies. Content-neutral, unlike
    `Instance.Identity.identityRealization`: `Ceiling.logRealization` needs
    id-monotonicity and the seed boundary on `a`'s closure discharged from
    the domain's own closure-building structure, and `Instance.Identity`
    has one (`chain`, newest-first, single-input by construction) to
    discharge them from. `LitePayload` does not: this file has no
    build-sequence abstraction (`LitePayload` is a bare payload, and each
    `a` is built ad hoc at its call site, per the deliberately light scope
    above). Without one, `logRealization` would need id-monotonicity
    asserted directly on `a`, a hypothesis this file cannot derive — an
    unconstructed realization, which `Ceiling.Junction` requires each
    instance to avoid. `countRealization` is unconditional and claims no
    more than `LitePayload` supports. -/
def suretyRealization (e0 : Entry) (a : Node (LitePayload ClassName)) :
    Ceiling.RecordRealization (LitePayload ClassName) Entry a :=
  Ceiling.countRealization e0 a

/-- **`surety_ceiling`** — the surety ceiling: one application of
    `Ceiling.ceiling` at this domain, under the domain's own `hfiber`, over
    the constructed `suretyRealization`. It states four things. No
    snapshot-sound scheme exists for `bindingClaim Genuine`: the
    determination failure, through the gate. For every scheme
    `S : Scheme Γ (bindingClaim Genuine)`, every genesis seed in `a`'s
    closure is undischargeable by `S` and stays on the trust surface
    regardless (`Ceiling.seeds_undischargeable_and_residual`). Under
    `Total`, the trust surface is exactly the closure's seeds. And under
    `Total`, every non-seed member is `derived` and carries, in the
    assumption basis, both a corroboration and a vouch for its own `id`:
    the verifiable case. -/
theorem surety_ceiling {Comm : Type} (Γ : Commitment Entry Comm)
    (Genuine : Record Entry → Context → Prop) (hfiber : ¬ Determined (bindingClaim Genuine))
    (e0 : Entry) (a : Node (LitePayload ClassName))
    (P : Policy Signer) (σ : Snapshot Signer ClassName) :
    (¬ ∃ S : Scheme Γ (bindingClaim Genuine), SnapshotSound S) ∧
    (∀ S : Scheme Γ (bindingClaim Genuine), ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Ceiling.Discharges Γ (bindingClaim Genuine) (suretyRealization e0 a) S m ∧
        m ∈ trustSurfaceI P σ a) ∧
    (TotalI P σ a → trustSurfaceI P σ a = (depclosure a).filter (fun m => m.seed?)) ∧
    (TotalI P σ a → ∀ m ∈ depclosure a, m.seed? = false →
      ∃ i payload inputs, m = .derived i payload inputs ∧
        (∃ s, Evidence.corroboration (Tag := ClassName) s i ∈ basisI P σ a) ∧
        (∃ s, Evidence.vouch s i (tagOf payload) ∈ basisI P σ a)) :=
  Ceiling.ceiling Γ (bindingClaim Genuine) hfiber a (suretyRealization e0 a) gate tagOf closureOk P σ

/-! ## The four non-vacuity witnesses (concrete `Unit` types) -/

section Nonvacuity

/-- The single concrete artifact every witness below reuses. -/
def p0 : LitePayload Unit := ⟨(), true, true⟩

def policyAll : Policy Unit := ⟨fun _ => true, fun _ => true⟩

def snapClosing (i : Nat) : Snapshot Unit Unit := [.vouch () i (), .corroboration () i]

/-- **A closed artifact**: `σ` supplies one admitted vouch and one
    admitted corroboration targeting it. -/
theorem w1_closed_artifact :
    classifyI policyAll (snapClosing 1) (Node.derived 1 p0 []) = .closed := by
  simp [classifyI, Ceiling.classify, established, corroborated, gate, tagOf, closureOk,
    policyAll, snapClosing, p0, Node.id]

/-- **Base-bounded `Total`**: a single artifact closing directly onto
    the genesis seed. -/
theorem w2_base_bounded_total :
    TotalI policyAll (snapClosing 1) (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) := by
  apply (total_iff_every_nonseed_closed gate tagOf closureOk policyAll (snapClosing 1)
    (Node.derived 1 p0 [genesisSeed (ClassName := Unit)])).mpr
  intro m hmem hnotseed
  have hlist : depclosure (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) =
      [Node.derived 1 p0 [genesisSeed (ClassName := Unit)], genesisSeed (ClassName := Unit)] := by
    rw [depclosure]; simp [genesisSeed, depclosure]
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Ceiling.classify, established, corroborated, gate, tagOf, closureOk,
      policyAll, snapClosing, p0, Node.id, genesisSeed, Node.seed?]
  · simp [Node.seed?] at hnotseed

/-- **Defeated `Total`**: the same shape, an empty snapshot —
    `establishGap` — defeats `Total` via `unclosed_member_defeats_total`. -/
theorem w3_defeated_total :
    ¬ TotalI policyAll ([] : Snapshot Unit Unit)
      (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) := by
  apply unclosed_member_defeats_total gate tagOf closureOk policyAll ([] : Snapshot Unit Unit)
    (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) (Node.derived 1 p0
      [genesisSeed (ClassName := Unit)])
  · exact self_mem_depclosure _
  · rfl
  · simp [Ceiling.classify, established, gate, tagOf]

/-- **`no_vouchers_no_total`, instantiated**: a policy admitting no
    vouchers forbids `Total` at a concrete non-seed artifact. -/
theorem w4_no_vouchers_no_total :
    ¬ TotalI (ClassName := Unit) ⟨fun _ => true, fun _ => false⟩
      ([] : Snapshot Unit Unit) (Node.derived 1 p0 []) :=
  no_vouchers_no_total gate tagOf closureOk ⟨fun _ => true, fun _ => false⟩
    ([] : Snapshot Unit Unit) (fun _ => rfl) (Node.derived 1 p0 []) rfl

end Nonvacuity

end Instance.SuretyLite
