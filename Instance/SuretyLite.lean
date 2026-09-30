import Docimastic

/-!
# Instance.SuretyLite — the surety ceiling, a deliberately light witness

The neutral core's instance: an abstract, vouch-shaped source-establishment
predicate. `surety_ceiling` instantiates
the general verification ceiling at this domain and exercises the
verifiable case (a closure that reaches `Total`) and the determination
failure through the wellFormed (`bindingClaim` is not record-determined, so it
admits no snapshot-sound scheme), together with the ceiling's seed facts:
no scheme discharges a genesis seed, and every seed stays on the trust
surface. It does not exercise the monotonicity or certifiability
failures; the certifiability failure's witnesses are the divergence
claims of `Effective.NonCertifiable`.

The general verification ceiling instantiated to the build domain is the
**surety ceiling**. This instance is deliberately light: no format or parse
gates, no corroboration quorum, no generator or Rice–Shapiro tightness
result. The full build-domain treatment is a follow-up paper, cited and not
reproduced here.

`LitePayload` has exactly three fields, `declaredClass`, `wellFormed` and
`closureModeOk`, and leaves both gates uninterpreted: giving them a concrete
format, parse or reproducibility reading belongs to the follow-up treatment,
not to this witness.
-/

namespace Instance.SuretyLite

open Factoring
open Docimastic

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
  Docimastic.classify wellFormed labelOf closureOk P σ m

abbrev openSurfaceI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (a : Node (LitePayload ClassName)) : List (Node (LitePayload ClassName)) :=
  Docimastic.openSurface wellFormed labelOf closureOk P σ a

abbrev basisI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (a : Node (LitePayload ClassName)) : EvidenceRecord Signer ClassName :=
  Docimastic.basis wellFormed labelOf closureOk P σ a

abbrev TotalI (P : Policy Signer) (σ : EvidenceRecord Signer ClassName)
    (a : Node (LitePayload ClassName)) : Prop :=
  Docimastic.Total wellFormed labelOf closureOk P σ a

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
    CONSTRUCTED, not assumed: `Docimastic.countRealization`, scoped to
    whichever `a` the caller supplies. Content-neutral: this file has no
    build-sequence abstraction (`LitePayload` is a bare payload, and each
    `a` is built ad hoc at its call site, per the deliberately light scope
    above), so a content-varying realization would need id-monotonicity and
    the seed boundary asserted directly on `a`, a hypothesis this file
    cannot derive — an unconstructed realization, which `Docimastic.Ceiling`
    requires each instance to avoid. `countRealization` is unconditional and
    claims no more than `LitePayload` supports. -/
def suretyRealization (e0 : Entry) (a : Node (LitePayload ClassName)) :
    Docimastic.RecordRealization (LitePayload ClassName) Entry a :=
  Docimastic.countRealization e0 a

/-- **`surety_ceiling`** — the surety ceiling: one application of
    `Docimastic.ceiling` at this domain, under the domain's own `hfiber`, over
    the constructed `suretyRealization`. It states four things. No
    snapshot-sound scheme exists for `bindingClaim Genuine`: the
    determination failure, through the wellFormed. For every scheme
    `S : Scheme Γ (bindingClaim Genuine)`, every genesis seed in `a`'s
    closure is undischargeable by `S` and stays on the trust surface
    regardless (`Docimastic.seeds_undischargeable_and_residual`). Under
    `Total`, the trust surface is exactly the closure's seeds. And under
    `Total`, every non-seed member is `derived` and carries, in the
    assumption basis, both a corroboration and a vouch for its own `id`:
    the verifiable case. -/
theorem surety_ceiling {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Genuine : Record Entry → Context → Prop) (hfiber : ¬ Factoring.Determined (bindingClaim Genuine))
    (e0 : Entry) (a : Node (LitePayload ClassName))
    (P : Policy Signer) (σ : EvidenceRecord Signer ClassName) :
    (¬ ∃ S : Scheme Γ (bindingClaim Genuine), SnapshotSound S) ∧
    (∀ S : Scheme Γ (bindingClaim Genuine), ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Docimastic.Discharges Γ (bindingClaim Genuine) (suretyRealization e0 a) S m ∧
        m ∈ openSurfaceI P σ a) ∧
    (TotalI P σ a → openSurfaceI P σ a = (depclosure a).filter (fun m => m.seed?)) ∧
    (TotalI P σ a → ∀ m ∈ depclosure a, m.seed? = false →
      ∃ i payload inputs, m = .derived i payload inputs ∧
        (∃ s, Evidence.corroboration (Label := ClassName) s i ∈ basisI P σ a) ∧
        (∃ s, Evidence.vouch s i (labelOf payload) ∈ basisI P σ a)) :=
  Docimastic.ceiling Γ (bindingClaim Genuine) hfiber a (suretyRealization e0 a) wellFormed labelOf closureOk P σ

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
  simp [classifyI, Docimastic.classify, established, corroborated, wellFormed, labelOf, closureOk,
    policyAll, snapClosing, p0, Node.id]

/-- **Base-bounded `Total`**: a single artifact closing directly onto
    the genesis seed. -/
theorem w2_base_bounded_total :
    TotalI policyAll (snapClosing 1) (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) := by
  apply (total_iff_every_nonseed_closed wellFormed labelOf closureOk policyAll (snapClosing 1)
    (Node.derived 1 p0 [genesisSeed (ClassName := Unit)])).mpr
  intro m hmem hnotseed
  have hlist : depclosure (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) =
      [Node.derived 1 p0 [genesisSeed (ClassName := Unit)], genesisSeed (ClassName := Unit)] := by
    rw [depclosure]; simp [genesisSeed, depclosure]
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Docimastic.classify, established, corroborated, wellFormed, labelOf, closureOk,
      policyAll, snapClosing, p0, Node.id, genesisSeed, Node.seed?]
  · simp [Node.seed?] at hnotseed

/-- **Defeated `Total`**: the same shape, an empty snapshot —
    `anonymous` — defeats `Total` via `unclosed_member_defeats_total`. -/
theorem w3_defeated_total :
    ¬ TotalI policyAll ([] : EvidenceRecord Unit Unit)
      (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) := by
  apply unclosed_member_defeats_total wellFormed labelOf closureOk policyAll ([] : EvidenceRecord Unit Unit)
    (Node.derived 1 p0 [genesisSeed (ClassName := Unit)]) (Node.derived 1 p0
      [genesisSeed (ClassName := Unit)])
  · exact self_mem_depclosure _
  · rfl
  · simp [Docimastic.classify, established, wellFormed, labelOf]

/-- **`no_vouchers_no_total`, instantiated**: a policy admitting no
    vouchers forbids `Total` at a concrete non-seed artifact. -/
theorem w4_no_vouchers_no_total :
    ¬ TotalI (ClassName := Unit) ⟨fun _ => true, fun _ => false⟩
      ([] : EvidenceRecord Unit Unit) (Node.derived 1 p0 []) :=
  no_vouchers_no_total wellFormed labelOf closureOk ⟨fun _ => true, fun _ => false⟩
    ([] : EvidenceRecord Unit Unit) (fun _ => rfl) (Node.derived 1 p0 []) rfl

end Nonvacuity

end Instance.SuretyLite
