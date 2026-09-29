import Core.Model

/-!
# Commitment — the abstract commitment scheme

Abstract commitment `C` with an extension-verification relation `VC` whose proofs are
sound and complete for growth by prefix, bundled as a `Commitment` structure so a scheme
can be built generically over any instance. Binding, the injectivity of `C`, is not a
further hypothesis: prefix is antisymmetric, so those extension proofs already force it
(`prefix_commitment_binds`, read on the structure as `Commitment.binding`).

Deliberately **not** a set of bare top-level axioms: binding **without** compression
(`C = id` is a valid instance; binding-with-compression is unsatisfiable) only
typechecks as a genuine non-vacuity witness if `Commitment` is a first-class structure
with multiple inhabitants, not a global axiom. `idCommitment` below is exactly that
witness.
-/

namespace EonEalm

variable {Entry : Type}

/-- An abstract commitment scheme over codomain `Comm` — the commitment function and
    the extension-verification relation `VC` with its soundness/completeness
    obligations. `VC h₀ h π` reads "`π` certifies that the record committing to `h₀`
    is a prefix of the record committing to `h`." No hypothesis is placed on `C`
    alone: injectivity follows from the two obligations (`Commitment.binding`), and
    compression is excluded with it (`no_commitment_over_bool`). -/
structure Commitment (Entry Comm : Type) where
  /-- The extension-proof witness type. -/
  VCProof : Type
  /-- The commitment function, poly-time-computable at the effective stratum (not
      modeled here). -/
  C : Record Entry → Comm
  /-- The extension-verification relation itself. -/
  VC : Comm → Comm → VCProof → Prop
  /-- `VC`-soundness: an accepting extension proof forces the genuine prefix relation.
      At the effective stratum this is discharged by collision extraction (accepting
      forgery ⟹ extracted hash collision); see `Core.CollisionExtraction` for the
      abstract shape of that transport. -/
  soundness : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → w₀ ⊑ w
  /-- `VC`-completeness: every genuine extension has a certifying proof. -/
  completeness : ∀ w₀ w, w₀ ⊑ w → ∃ π, VC (C w₀) (C w) π

/-- A commitment to the list model is a commitment to records growing by
    prefix (`Factoring.Commitment` at `prefixGrowth`), the same data with
    soundness read at commitments. -/
def Commitment.extension {Comm : Type} (Γ : Commitment Entry Comm) :
    Factoring.Commitment (prefixGrowth Entry) Comm where
  C := Γ.C
  VCProof := Γ.VCProof
  VC := Γ.VC
  sound w₀ w π h := Γ.soundness w₀ w _ _ π h rfl rfl
  complete := Γ.completeness

/-- **Extension proofs bind at prefix growth.** A commitment whose extension
    proofs are sound and complete for growth by prefix is injective. At a
    collision `C w = C w'`, completeness supplies a proof that `w` grew from
    itself, which the collision presents as a proof from `C w` to `C w'`;
    soundness reads it as `w ⊑ w'`, symmetrically as `w' ⊑ w`, and prefix is
    antisymmetric (`ext_antisymm`). So the commitment `Factoring.trichotomy`
    takes at prefix growth already carries the injectivity `Factoring.snapshot`
    assumes as its binding hypothesis: binding enters both legs. Antisymmetry is
    the one property of the order used; over a growth without it, the same
    argument yields growth both ways and nothing more. -/
theorem prefix_commitment_binds {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ∀ w w', Γ.C w = Γ.C w' → w = w' := by
  intro w w' h
  obtain ⟨π, hπ⟩ := Γ.complete w w (ext_refl w)
  obtain ⟨π', hπ'⟩ := Γ.complete w' w' (ext_refl w')
  exact ext_antisymm (Γ.sound w w' π (h ▸ hπ)) (Γ.sound w' w π' (h ▸ hπ'))

/-- Binding: `C(w) = C(w′) ⟹ w = w′`. A theorem of the structure, not a hypothesis:
    `prefix_commitment_binds` read through `Commitment.extension`. -/
theorem Commitment.binding {Comm : Type} (Γ : Commitment Entry Comm) :
    ∀ w w', Γ.C w = Γ.C w' → w = w' :=
  prefix_commitment_binds Γ.extension

/-- Non-vacuity witness: `Comm := Record`, `C := id`, and `VC` the extension relation
    itself (no cryptography, no compression). Confirms the `Commitment` structure's
    fields are jointly satisfiable. -/
noncomputable def idCommitment : Commitment Entry (Record Entry) where
  VCProof := Unit
  C := id
  VC := fun h₀ h _ => h₀ ⊑ h
  soundness := fun _w₀ _w _h₀ _h _π hvc h₀eq heq => by
    simp only [id] at h₀eq heq; rw [h₀eq, heq] at hvc; exact hvc
  completeness := fun w₀ w hext => ⟨(), by simpa using hext⟩

/-! ## Incompressibility — binding's price, mechanized

The module doc-comment above records "binding-with-compression is unsatisfiable" as
a design note. It is a theorem. `Commitment.binding` says `C` is injective, so every
`Commitment Comm` exhibits an injection `Record ↪ Comm`: the codomain is at least
as large as the entire record space. A digest space — a codomain *smaller* than
`Record` — therefore admits no `Commitment` at all, and no construction can supply
one. `Bool` is the smallest digest space and settles the general shape: one entry
already makes the record space larger than any two-element codomain. -/

/-- Incompressibility, abstract form: a `Commitment` codomain receives all of
    `Record` injectively. Compression is not merely unassumed — it is excluded. -/
theorem commitment_codomain_embeds_record {Comm : Type} (Γ : Commitment Entry Comm) :
    ∃ f : Record Entry → Comm, ∀ w w', f w = f w' → w = w' :=
  ⟨Γ.C, Γ.binding⟩

/-- Pigeonhole at the smallest digest space: given one entry, `[]`, `[e]`, `[e, e]`
    are three distinct records and `Bool` has two values, so two must collide. -/
theorem no_injection_record_to_bool (e : Entry) (f : Record Entry → Bool)
    (hinj : ∀ w w', f w = f w' → w = w') : False := by
  have key : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases key (f []) (f [e]) (f [e, e]) with h | h | h
  · exact absurd (hinj _ _ h) (by simp)
  · exact absurd (hinj _ _ h) (by simp)
  · exact absurd (hinj _ _ h) (by simp)

/-- A one-bit digest space hosts no commitment. The obstruction is injectivity,
    which sound and complete extension proofs at prefix growth already force
    (`prefix_commitment_binds`): to express a compressing hash, extension soundness
    must be weakened to its computational form, sound up to a collision
    (`Core.CollisionExtraction`). -/
theorem no_commitment_over_bool (e : Entry) (Γ : Commitment Entry Bool) : False :=
  no_injection_record_to_bool e Γ.C Γ.binding

/-! ## The converse — binding is forced, not chosen

`Commitment.binding` reaches injectivity from the extension proofs. Snapshot
verification **forces** it too, with no extension proof in sight: a colliding
commitment admits no verifier that is both complete and sound for a claim separating
the colliding pair, and a separating claim can always be taken record-determined
(`"the record is w"`). So over the class of determined claims, admitting sound offline
verification is *equivalent* to injectivity, and binding is a characterization rather
than a stipulation.

Note what the hypothesis is and is not. **Uniformity** is doing the work: a
commitment sound for *some* claims need not be injective, which is exactly the
deployed situation — a Merkle root is sound for inclusion and consistency claims
under collision-resistance, never for arbitrary claims information-theoretically.
Uniform soundness is what no digest can have.

The consequence belongs to the polynomial stratum and is why that stratum differs in
kind rather than degree from the ones above it: injectivity forces the codomain to
receive all of `Record`, so a *succinct* commitment must surrender uniform
information-theoretic soundness. Stating that quantitatively needs a size measure on
`Entry`, which this package deliberately does not have (`Core.Model`); the
`Bool` endpoint below is the qualitative form, and it is enough to fix the shape. -/

/-- No verifier is both complete and sound at a collision. If `Cw w₁ = Cw w₂` while
    `ψ` separates `w₁` from `w₂`, then the certificate completeness supplies at `w₁`
    is accepted at `w₂` — the verifier cannot tell them apart, it sees only the
    commitment — and soundness turns that acceptance into `ψ w₂`.

    **Read against `Core.CollisionExtraction.no_false_acceptance_of_noCollision`:**
    the two are related, not duplicated. This theorem is the GENERAL direction —
    an arbitrary verifier `V` *assumed* complete and sound, contradicted by any
    collision that separates a claim, no injectivity hypothesis anywhere. The
    `CollisionExtraction` theorem is the SPECIFIC direction — the one witness/checker
    verifier this package actually builds schemes from, *derived* sound from
    `NoCollision` (injectivity) via `collision_extraction_reduction`, rather than
    assumed. Read together: this theorem says what a collision costs any scheme;
    that one says what buys soundness back for the one scheme this package
    constructs. Neither derives the other — they sit on opposite sides of the same
    assumption. -/
theorem no_soundness_at_a_collision {Comm Proof : Type}
    (Cw : Record Entry → Comm) (V : Comm → Proof → Prop) (ψ : Record Entry → Prop)
    (hcomplete : ∀ w, ψ w → ∃ c, V (Cw w) c)
    (hsound : ∀ w c, V (Cw w) c → ψ w)
    {w₁ w₂ : Record Entry} (hcol : Cw w₁ = Cw w₂)
    (h₁ : ψ w₁) (h₂ : ¬ ψ w₂) : False := by
  obtain ⟨c, hc⟩ := hcomplete w₁ h₁
  exact h₂ (hsound w₂ c (hcol ▸ hc))

/-- **Binding is forced.** A commitment function admitting complete, sound offline
    verification for *every* record-determined claim is injective — forced here by
    snapshot verification, as `Commitment.binding` is by extension proofs. The
    separating claim is the sharpest determined one available, `fun u => u = w`. -/
theorem binding_forced_of_uniform_soundness {Comm : Type} (Cw : Record Entry → Comm)
    (huniform : ∀ ψ : Record Entry → Prop, ∃ (Proof : Type) (V : Comm → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) :
    ∀ w w', Cw w = Cw w' → w = w' := by
  intro w w' hcol
  obtain ⟨Proof, V, hcomplete, hsound⟩ := huniform (fun u => u = w)
  obtain ⟨c, hc⟩ := hcomplete w rfl
  exact (hsound w' c (hcol ▸ hc)).symm

/-- The chain closed at the smallest digest space: uniform soundness forces
    injectivity, and `Bool` receives no injection from `Record`. So a one-bit digest
    hosts no uniformly-sound offline verification — and the obstruction is *soundness
    itself*, not a missing construction. This is `no_commitment_over_bool` with the
    commitment's extension proofs replaced by uniform snapshot soundness, the other
    hypothesis that entails injectivity, so nothing is assumed about the commitment
    beyond what snapshot verification is asked to deliver. -/
theorem no_uniform_soundness_over_bool (e : Entry) (Cw : Record Entry → Bool)
    (huniform : ∀ ψ : Record Entry → Prop, ∃ (Proof : Type) (V : Bool → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) : False :=
  no_injection_record_to_bool e Cw (binding_forced_of_uniform_soundness Cw huniform)

/-! ## A computable commitment witness

`idCommitment` above is `noncomputable` and carries no `Decidable` instance, so it
cannot witness a decidable-verifier stratum's "`VC` decidable" requirement. `⊑` (`Ext`)
is a bare `∃`, not decidable in general over an abstract `Entry`; under
`[DecidableEq Entry]` a prefix check is a standard structural walk, so this section
adds a genuinely computable decision procedure for `⊑` and a decidable `Commitment`
built on it — additive only, `idCommitment` itself is untouched. -/

/-- Decision procedure for `⊑` given decidable equality on `Entry`: `w` is a prefix of
    `w'` iff they agree element-wise up to `w`'s length. -/
def extDec [DecidableEq Entry] : Record Entry → Record Entry → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then extDec as bs else false

theorem extDec_iff [DecidableEq Entry] :
    ∀ w w' : Record Entry, extDec w w' = true ↔ w ⊑ w'
  | [], w' => by simp [extDec, Ext]
  | _ :: _, [] => by
      simp only [extDec, Bool.false_eq_true, false_iff]
      rintro ⟨u, hu⟩
      simp at hu
  | a :: as, b :: bs => by
      simp only [extDec]
      split
      · rename_i hab
        subst hab
        rw [extDec_iff as bs]
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, by simp [hu]⟩
        · rintro ⟨u, hu⟩
          exact ⟨u, by simpa using hu⟩
      · rename_i hab
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨u, hu⟩
        simp at hu
        exact hab hu.1.symm

/-- `⊑` is decidable given decidable equality on `Entry`. -/
instance instDecidableExt [DecidableEq Entry] (w w' : Record Entry) : Decidable (w ⊑ w') :=
  decidable_of_iff (extDec w w' = true) (extDec_iff w w')

/-- A computable commitment witness: same `C := id`, no-compression shape as
    `idCommitment`, but under `[DecidableEq Entry]`, where `VC` resolves through
    `instDecidableExt` rather than being merely propositional. -/
def idCommitmentComp [DecidableEq Entry] : Commitment Entry (Record Entry) where
  VCProof := Unit
  C := id
  VC := fun h₀ h _ => h₀ ⊑ h
  soundness := fun _w₀ _w _h₀ _h _π hvc h₀eq heq => by
    simp only [id] at h₀eq heq; rw [h₀eq, heq] at hvc; exact hvc
  completeness := fun w₀ w hext => ⟨(), by simpa using hext⟩

/-- `idCommitmentComp`'s `VC` is decidable. -/
instance instDecidableIdCommitmentCompVC [DecidableEq Entry]
    (h₀ h : Record Entry) (π : Unit) : Decidable (idCommitmentComp.VC h₀ h π) := by
  show Decidable (h₀ ⊑ h)
  infer_instance

end EonEalm
