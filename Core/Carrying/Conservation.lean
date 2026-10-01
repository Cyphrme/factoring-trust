import Core.Operations.Reindex

/-!
# Part 5: what happens when a claim is carried to another record?

A claim settled over one record is read over another: a record that extends
it with entries of new kinds, a record that carries its commitments, or a
record holding two views of one history. This part asks which conditions the
carrying keeps, and which trust it moves.

**What this part takes as given, forces and absorbs.** It forces no
component and takes none as given beyond parts 1 and 2. Carrying is part 3's
two operations on claims: reindexing along a map of records (Conservation,
this module) and existential image along a relation (Image,
`Core.Carrying.Image`). Equivocation is a claim reindexed along a pair of
growth maps (`Core.Carrying.Equivocation`).

## Conservation

A neutral extension of the record neither cures nor creates the trust a
claim owes. Read a claim `φ` over a larger record type `R'` through a map
`r : R' → R` that has a section `s` (`r ∘ s` the identity): the reindexed
claim `reindex r φ` is determined, monotone or certifiable exactly when `φ`
is. Each clause is `reflect` at the retraction, with the condition's
stability under reindexing along `r` and along `s`:

* determination along any maps (`conservation_determined_iff`);
* monotonicity along growth maps (`conservation_monotone_iff`);
* certifiability along maps the stratum admits, at a closed stratum
  (`conservation_certifiable_iff`, through `Certifiable.pull`).

The log's coproduct alphabet, a record of entries extended with entries of
new kinds and the erasure of those, is the example
(`Core.Carrying.AtTheLog`).
-/

namespace Factoring

universe u

variable {R R' X : Type} {S : Stratum.{u}}

/-- **Certifiability is stable under reindexing along an admissible map**, at
    a closed stratum: the checker reads the record's image. -/
theorem Certifiable.pull (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'} {f : R' → R}
    (hf : S.Fn eR' eR f) {φ : R → X → Prop} (h : Certifiable S eR φ) :
    Certifiable S eR' (reindex f φ) := by
  obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
  exact ⟨W, eW, fun w t => Chk (f w) t,
    hS.dec_comp (f := fun q : R' × W => (f q.1, q.2)) hChk
      (hS.fn_pair (hS.fn_comp hf hS.fn_fst) hS.fn_snd),
    fun w ξ => hφ (f w) ξ⟩

/-- **Conservation, determination.** Reindexing along a map with a section
    preserves and reflects determination. -/
theorem conservation_determined_iff (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w)
    {φ : R → X → Prop} : Determined (reindex r φ) ↔ Determined φ :=
  ⟨reflect Determined Determined r s hrs (fun _ h => Determined.pull s h), Determined.pull r⟩

/-- **Conservation, monotonicity.** Reindexing along a growth map with a
    section that is a growth map preserves and reflects monotonicity. -/
theorem conservation_monotone_iff {G : Growth R} {G' : Growth R'} (r : R' → R) (s : R → R')
    (hrs : ∀ w, r (s w) = w) (hr : ∀ w w', G'.grow w w' → G.grow (r w) (r w'))
    (hs : ∀ w w', G.grow w w' → G'.grow (s w) (s w')) {φ : R → X → Prop} :
    Monotone G' (reindex r φ) ↔ Monotone G φ :=
  ⟨reflect (Monotone G) (Monotone G') r s hrs (fun _ h => Monotone.pull s hs h),
    Monotone.pull r hr⟩

/-- **Conservation, certifiability**, at a closed stratum: reindexing along an
    admissible map with an admissible section preserves and reflects
    certifiability. -/
theorem conservation_certifiable_iff (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'}
    (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w) (hr : S.Fn eR' eR r)
    (hs : S.Fn eR eR' s) {φ : R → X → Prop} :
    Certifiable S eR' (reindex r φ) ↔ Certifiable S eR φ :=
  ⟨reflect (Certifiable S eR) (Certifiable S eR') r s hrs (fun _ h => Certifiable.pull hS hs h),
    Certifiable.pull hS hr⟩

end Factoring
