import Log.WindowScheme
import Core

/-!
# Log.OffImage — the bounded window scheme is not image-sound

**Rank: structures (3), the log; a necessity witness.** It reads Image
(`Core.Maps.Image`: `Factoring.readsLift_of`,
`Factoring.forced_of_readsLift`) and the bounded window scheme
(`Log.WindowScheme`), and contributes the witness that Image's premise,
image-soundness, cannot be dropped: the scheme's own hypotheses do not give
it (`windowScheme_not_imageSound`).

A verifier over one record's commitments reads a claim carried into another
record when it is complete and *image-sound*, and, when the other record's
carrier entry is injective, only then: every acceptance, at any
value of the commitment codomain, exhibits a record committing to that value
and satisfying the claim (`Factoring.readsLift_of`,
`Factoring.forced_of_readsLift`).

The bounded window scheme `Log.Window.windowScheme` is enduring-sound under `OpeningSound`, and complete under `OpeningCompleteOn`
for the blocks its decomposition names. `OpeningSound` constrains an opener
only at commitments some record produces (`Γ.C w`); it says nothing about a
digest outside `Γ.C`'s image. This module shows that silence is real: some
opener meeting both hypotheses accepts a certificate at such a digest, so the
scheme built from it is not image-sound, and no injective carrier reads a
lifted claim through it.

What is shown is existential in the opener and in the answer `v`, which is one
some record realizes: the hypotheses under which the bounded schemes are proved
sound do not make them image-sound. It is not a claim that every opener, or
every answer, fails. Reading a lifted claim through a bounded scheme
therefore needs a guarantee the model does not grant — in deployment,
knowledge soundness, which asks an efficient extractor to recover a record
from any accepting prover, closing the gap computationally rather than by
anything stated here.

`windowScheme_not_imageSound` is stated for every monoid, measure,
decomposition and completeness predicate, so it covers the paper's
instantiations as they stand: `binaryCover` with `P := Aligned`, and
through it `Log.Consistency.compactPrefixScheme`, which is `windowScheme` at
`compactMonoid`. `someCommitment` supplies the
digest outside the image the theorem assumes.
-/

namespace Log.OffImage

open Factoring Log
open Log.Window (Block Decomposition BlockOpener blockFold OpeningSound OpeningCompleteOn
  windowScheme)
open Log.Indexed

variable {Entry Comm M : Type} (Γm : FoldMonoid M)
  (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)

/-- An opener that answers honestly at every commitment a record produces and
    accepts anything at a digest no record produces. `OpeningSound` and
    `OpeningCompleteOn` both quantify over records, so neither can see the
    first disjunct, the acceptance off the image. -/
def offImageOpener (μ : Entry × Nat → M) : BlockOpener Comm M where
  openBlock h blk m :=
    (∀ w, Γ.C w ≠ h) ∨ ∃ w, Γ.C w = h ∧ blk.1 + blk.2 ≤ w.length ∧ m = blockFold Γm μ w blk

/-- At a produced commitment the first disjunct is false, and binding makes
    the record behind the second the one that produced it. -/
theorem offImageOpener_sound (μ : Entry × Nat → M) :
    OpeningSound Γm Γ (offImageOpener Γm Γ μ) μ := by
  rintro w blk m (hout | ⟨w', hw', hp, hm⟩)
  · exact absurd rfl (hout w)
  · obtain rfl := prefix_commitment_binds Γ w' w hw'
    exact ⟨hp, hm⟩

/-- Complete for every predicate `P`, so the counterexample does not rely on
    a narrow completeness grant. -/
theorem offImageOpener_complete (μ : Entry × Nat → M) (P : Block → Prop) :
    OpeningCompleteOn Γm Γ (offImageOpener Γm Γ μ) μ P :=
  fun w _ _ hp => Or.inr ⟨w, rfl, hp, rfl⟩

/-- **The bounded window scheme is not image-sound.** A necessity witness:
    image-soundness, Image's premise, cannot be dropped. Given any commitment
    with a digest `h` outside its image, some opener satisfies `OpeningSound`
    and `OpeningCompleteOn P` — the hypotheses
    `Log.Window.windowScheme_enduringSound` takes — while the scheme built
    from it accepts a certificate at `h`. So for every claim `ψ` it fails
    `ImageSound`, the form `readsLift_of` takes and `forced_of_readsLift`
    forces, and no injective carrier reads a claim lifted through it. The
    answer `v` is one some record realizes, so the acceptance is not an
    artifact of an unreachable answer. -/
theorem windowScheme_not_imageSound [Inhabited Entry] {V : Type}
    (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) {a b : Nat} (hab : a ≤ b)
    (P : Block → Prop) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (hout : ∀ w, Γ.C w ≠ h) :
    ∃ (Op : BlockOpener Comm M) (_ : OpeningSound Γm Γ Op μ)
      (hc : OpeningCompleteOn Γm Γ Op μ P) (v : V),
      let S := windowScheme Γm Γ Op D Context μ finalize a b v P hc hP
      (∃ c, S.V h c) ∧
      (∀ ψ : Record Entry → Prop, ¬ Factoring.ImageSound Γ.C ψ S.V) ∧
      (∀ {EB : Type} (embed : Comm → EB), (∀ x y, embed x = embed y → x = y) →
        ∀ ψ, ¬ Factoring.ReadsLift embed Γ.C ψ S.V) := by
  let w₀ : Record Entry := List.replicate b default
  have hb : b ≤ w₀.length := by simp [w₀]
  let Op := offImageOpener Γm Γ μ
  let hc := offImageOpener_complete Γm Γ μ P
  let v := finalize a b (indexedFold Γm μ w₀ a b)
  -- The verifier never reads `Context`; `Unit` supplies the context
  -- completeness asks for, and the certificate it yields at `w₀` is the one
  -- accepted at `h`.
  obtain ⟨c, hmap, _, _, hrec⟩ :=
    (windowScheme Γm Γ Op D Unit μ finalize a b v P hc hP).complete w₀ () ⟨hab, hb, rfl⟩
  have hacc : (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c :=
    ⟨hmap, hab, fun _ _ => Or.inl hout, hrec⟩
  refine ⟨Op, offImageOpener_sound Γm Γ μ, hc, v, ⟨c, hacc⟩, ?_, ?_⟩
  · intro ψ himg
    obtain ⟨w, hw, _⟩ := himg h c hacc
    exact hout w hw
  · intro EB embed hinj ψ hr
    obtain ⟨w, hw, _⟩ := (Factoring.forced_of_readsLift embed hinj Γ.C _ hr).2 h c hacc
    exact hout w hw

/-- A lawful commitment whose codomain is strictly larger than its image:
    `C := some`, with `none` produced by no record — the hypothesis of
    `windowScheme_not_imageSound`, met. -/
def someCommitment : Factoring.Commitment (prefixGrowth Entry) (Option (Record Entry)) where
  C := some
  VCProof := Unit
  VC h₀ h _ := ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ w₀ ⊑ w
  sound := by
    rintro _ _ _ ⟨a, b, h0, hh, hab⟩
    obtain rfl := Option.some.inj h0
    obtain rfl := Option.some.inj hh
    exact hab
  complete w₀ w hext := ⟨(), w₀, w, rfl, rfl, hext⟩

/-- `someCommitment` is image-sound: its extension check accepts only between
    committed values. So image soundness is satisfiable with content, where
    `Factoring.enduringScheme_not_imageSound` shows it is not automatic, and
    the scheme over this commitment fails it although the commitment does
    not (`windowScheme_not_imageSound`). -/
example : Factoring.VCImageSound (someCommitment (Entry := Entry)) := by
  rintro w₀ h π ⟨w₀', w, hw₀, rfl, _⟩
  exact ⟨w, rfl⟩

/-- `none` is outside `someCommitment`'s image. -/
theorem someCommitment_none_off_image : ∀ w, (someCommitment (Entry := Entry)).C w ≠ none :=
  fun _ => Option.some_ne_none _

end Log.OffImage

open Factoring

/-! ## An instance at the paper's parameters -/

/-- `windowScheme_not_imageSound` at the binary cover with `P := Aligned`,
    the prefix scheme's own decomposition and completeness predicate, over
    the list monoid at `Entry := Bool`, with `someCommitment`'s `none` as the
    digest no record produces. -/
example :=
  Log.OffImage.windowScheme_not_imageSound (Log.listMonoid Bool)
    Log.OffImage.someCommitment Log.Window.binaryCover Bool
    (fun p => [p.1]) (fun _ _ x => x) (Nat.zero_le 4)
    Log.Window.Aligned Log.Window.binaryCover_aligned
    none Log.OffImage.someCommitment_none_off_image
