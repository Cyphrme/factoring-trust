import Checks.Laws
import Lean.Elab.Command

/-!
# Checks.Directions — which way the proofs run

Two results are stated without the stratum's closure, and must stay so, and
one result must not be derived from the characterization. `#directions`
fails the build when either direction is reversed. The settings of trust
owed each carry only their own premises, and their pinned signatures fail
the build when one moves.

* **D1.** The collapse of a verifiable claim, from which its readings as
  determined and as monotone follow, holds at any stratum. Its statement
  uses neither `Stratum.Closed` nor `Stratum.Fn`: it is not a condition of
  the closure the characterization needs.
* **D2.** Admission is its own law, not a corollary of the
  characterization. The statements of its declarations use neither closure
  constant, and no proof reached from theirs names
  `Factoring.characterization`. The proofs reached are the ones `#rests_on`
  enters (`Checks.Laws`): a project declaration is entered unless it is
  registered, as a law's declaration or as a biconditional, and a
  registered one stops the traversal. A name counts whether or not the
  proof uses it, so D2 fails on everything `#rests_on` would charge to the
  characterization and also on a mention it would not, such as an unused
  `have`.

* **D3.** Each of `non_crossing`'s eight lines, and each of the four lines
  of a design (`Core.Owed.DesignReduction`), carries only its own premises.
  Their signatures are pinned below, so a hypothesis moving onto a line it
  does not belong to fails the build.

"Uses" is direct use: a constant the statement's own term names. The
collapse is about a verifiable claim, and `Verifiable` mentions the
stratum's maps in its definition; what D1 forbids is a hypothesis on the
statement, not the stratum the statement is about.

## The governed names are data

The gates name no declaration. They read `table`, whose rows are the D1
readings, the D2 declarations, the closure constants and the
characterization. A row is dropped only by a signed cut that names its
successor, and the successor takes the row. An empty row fails the build, so
a gate cannot pass by governing nothing.
-/

namespace Checks.Directions

open Lean Elab Command

/-- The names the direction gates govern. -/
structure Table where
  /-- D1: readings stated without the closure. -/
  readings : Array Name
  /-- D2: the Admission declarations. -/
  admission : Array Name
  /-- The constants of the closure the characterization needs. -/
  closure : Array Name
  /-- The theorem D2's proofs must not reach. -/
  characterization : Name

/-- The governed names. -/
def table : Table where
  readings := #[``Factoring.Verifiable.collapse]
  admission := #[``Factoring.writeOnce_iff]
  closure := #[``Factoring.Stratum.Closed, ``Factoring.Stratum.Fn]
  characterization := ``Factoring.characterization

/-- The closure constants the statement of `n` names directly. -/
def closureIn (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci => table.closure.filter ci.type.getUsedConstants.contains
  | none => #[]

/-- Whether `target` is named in the proofs of `law`'s declarations or of
    any declaration they reach, entering exactly the declarations
    `Checks.Laws.role` enters. -/
partial def reaches (env : Environment) (law : Checks.Laws.Law) (target : Name) : Bool :=
  go (law.decls.filterMap fun d => (env.find? d).bind (·.value?)).toList {}
where
  go : List Expr → NameSet → Bool
    | [], _ => false
    | v :: rest, entered => Id.run do
      let mut todo := rest
      let mut entered := entered
      for c in v.getUsedConstants do
        if c == target then return true
        if let .enter := Checks.Laws.role env law c then
          unless entered.contains c do
            entered := entered.insert c
            if let some w := (env.find? c).bind (·.value?) then todo := w :: todo
      return go todo entered

/-- `#directions`: D1 and D2 over `table`, as the module documentation
    states. -/
elab "#directions" : command => do
  let env ← getEnv
  let t := table
  if t.readings.isEmpty || t.admission.isEmpty || t.closure.isEmpty then
    throwError "directions: a row of the table is empty, so a gate governs nothing"
  let mut problems : Array MessageData := #[]
  for (gate, names) in [("D1", t.readings), ("D2", t.admission)] do
    for n in names do
      for c in closureIn env n do
        problems := problems.push m!"{gate}: the statement of {n} uses {c}"
  if reaches env { name := "D2", decls := t.admission } t.characterization then
    problems := problems.push
      m!"D2: {t.characterization} is named in the proofs reached from {t.admission.toList}"
  unless problems.isEmpty do
    throwError m!"directions:\n{MessageData.joinSep problems.toList "\n"}"
  logInfo "D1 and D2 hold"

end Checks.Directions

/-! ## D3: the settings' signatures, pinned -/

/--
info: @Factoring.non_crossing_hidden_S_G : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {Comm : Type}
  {eR : S.Enc R} {eC : S.Enc Comm},
  S.Closed →
    ∀ (Γ : Factoring.Commitment G Comm) (eπ : S.Enc Γ.VCProof),
      S.Fn eR eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          ∀ (φ : R → X → Prop),
            Factoring.Verifiable S eC Γ.C G.grow φ ↔ Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.non_crossing_hidden_S_G

/--
info: @Factoring.non_crossing_hidden_S_eq : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eR : S.Enc R}
  {eC : S.Enc Comm},
  S.Closed →
    ∀ (C : R → Comm),
      S.Fn eR eC C →
        (∀ (w w' : R), C w = C w' → w = w') →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop), Factoring.Verifiable S eC C Eq φ ↔ Factoring.Certifiable S eR φ
-/
#guard_msgs in
#check @Factoring.non_crossing_hidden_S_eq

/--
info: @Factoring.non_crossing_hidden_oracle_G : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type}
  (Γ : Factoring.Commitment G Comm) (φ : R → X → Prop),
  Factoring.Verifiable Factoring.oracle () Γ.C G.grow φ ↔ Factoring.Determined φ ∧ Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.non_crossing_hidden_oracle_G

/--
info: @Factoring.non_crossing_hidden_oracle_eq : ∀ {R X Comm : Type} (C : R → Comm),
  (∀ (w w' : R), C w = C w' → w = w') →
    ∀ (φ : R → X → Prop), Factoring.Verifiable Factoring.oracle () C Eq φ ↔ Factoring.Determined φ
-/
#guard_msgs in
#check @Factoring.non_crossing_hidden_oracle_eq

/--
info: @Factoring.non_crossing_recorded_S_G : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {Comm : Type}
  {eR : S.Enc R} {eX : S.Enc X} {eC : S.Enc Comm},
  S.Closed →
    ∀ (Γ : Factoring.Commitment G Comm) (eπ : S.Enc Γ.VCProof),
      S.Fn eR eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop),
              Factoring.Verifiable S (S.prod eC eX) Γ.withCtx.C (Factoring.withCtx G).grow (Factoring.recorded φ) ↔
                Factoring.CertifiableGiven S eR eX φ ∧ Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.non_crossing_recorded_S_G

/--
info: @Factoring.non_crossing_recorded_S_eq : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eR : S.Enc R}
  {eX : S.Enc X} {eC : S.Enc Comm},
  S.Closed →
    ∀ (C : R → Comm),
      S.Fn eR eC C →
        (∀ (w w' : R), C w = C w' → w = w') →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
              ∀ (φ : R → X → Prop),
                Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (C p.1, p.2)) Eq (Factoring.recorded φ) ↔
                  Factoring.CertifiableGiven S eR eX φ
-/
#guard_msgs in
#check @Factoring.non_crossing_recorded_S_eq

/--
info: @Factoring.non_crossing_recorded_oracle_G : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type}
  (Γ : Factoring.Commitment G Comm) (φ : R → X → Prop),
  Factoring.Verifiable Factoring.oracle () Γ.withCtx.C (Factoring.withCtx G).grow (Factoring.recorded φ) ↔
    Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.non_crossing_recorded_oracle_G

/--
info: @Factoring.non_crossing_recorded_oracle_eq : ∀ {R X Comm : Type} (C : R → Comm),
  (∀ (w w' : R), C w = C w' → w = w') →
    ∀ (φ : R → X → Prop),
      Factoring.Verifiable Factoring.oracle () (fun p ↦ (C p.1, p.2)) Eq (Factoring.recorded φ) ↔ True
-/
#guard_msgs in
#check @Factoring.non_crossing_recorded_oracle_eq

/--
info: @Factoring.design_S_G : ∀ {R X D : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {o : R → X → D} {Comm : Type} {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm}
      (Γ : Factoring.Commitment (Factoring.designGrowth G o) Comm) (eπ : S.Enc Γ.VCProof),
      S.Fn (S.prod eR eD) eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          ∀ (φ : R → X → Prop),
            Factoring.VerifiableUnder S eC Γ.C (Factoring.designGrowth G o).grow o φ ↔
              Factoring.CertifiableUnder S eR eD o φ ∧ Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.design_S_G

/--
info: @Factoring.design_S_Eq : ∀ {R X D : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {o : R → X → D} {Comm : Type} {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm} (C : R × D → Comm),
      (∀ (p q : R × D), C p = C q → p = q) →
        S.Fn (S.prod eR eD) eC C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop), Factoring.VerifiableUnder S eC C Eq o φ ↔ Factoring.CertifiableUnder S eR eD o φ
-/
#guard_msgs in
#check @Factoring.design_S_Eq

/--
info: @Factoring.design_oracle_G : ∀ {R X D : Type} {G : Factoring.Growth R} {o : R → X → D} {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.designGrowth G o) Comm) (φ : R → X → Prop),
  Factoring.VerifiableUnder Factoring.oracle () Γ.C (Factoring.designGrowth G o).grow o φ ↔
    Factoring.DeterminedUnder o φ ∧ Factoring.Monotone G φ
-/
#guard_msgs in
#check @Factoring.design_oracle_G

/--
info: @Factoring.design_oracle_Eq : ∀ {R X D : Type} {o : R → X → D} {Comm : Type} (C : R × D → Comm),
  (∀ (p q : R × D), C p = C q → p = q) →
    ∀ (φ : R → X → Prop), Factoring.VerifiableUnder Factoring.oracle () C Eq o φ ↔ Factoring.DeterminedUnder o φ
-/
#guard_msgs in
#check @Factoring.design_oracle_Eq
