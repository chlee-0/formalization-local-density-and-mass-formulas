import LocalDensityMass.Invariants.InvariantBorelMeasureUniqueness
import LocalDensityMass.LocalDensity.Dyadic.DyadicSmoothModelResidueMass

/-! The canonical-coordinate volume factor in `eq:smooth-model-density`.
The residue labels are the special-fibre points of the smooth orthogonal model. -/

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal

namespace LocalDensityMass.Manuscript.Section08

open AffineEtaleReduction FiniteExtension Section07

universe u

local instance choCanonicalVolume_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance choCanonicalVolume_charZero : CharZero F := FiniteExtension.charZero F
local instance choCanonicalVolume_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance choCanonicalVolume_ultrametric : IsUltrametricDist F := ultrametric F
local instance choCanonicalVolume_proper : ProperSpace F := proper F
local instance choCanonicalVolume_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance choCanonicalVolume_residueFintype : Fintype (Residue F) := residueFintype F
local instance choCanonicalVolume_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance choCanonicalVolume_adicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) := integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- On the whole Cho integral model the normalized coordinate Haar measure
is uniquely specified by its congruence cylinder masses. Every rational point
of the terminal special fibre labels a cylinder of mass `(q^d)⁻¹`,
so the total mass is its point count times that factor.

This also retains the comparison by total mass for finite left-invariant
Borel measures on the same integral points, without a chart or a physical
measure hypothesis. Identification with integration of an invariant
differential form is a separate comparison step. -/
theorem choCanonicalResidueVolume
    (hm : L.geometricDilatationStage_identityDefect (base F) 0 ≤ m) :
    let A := Integers F
    let D := base F
    let κ := Residue F
    let C := L.wholeRhoFibreRing D
    let X := C →ₐ[A] A
    let Q (k : ℕ) := C →ₐ[A] CongruenceRing D.uniformizer (k + 1)
    let red := smoothModelReduction L D
    let K (k : ℕ) (p : Q k) := {x : X | red k x = p}
    let P := affine (A := κ) κ ⟶ L.componentResidueObject D m
    let label := smoothModelResidueLabelEquiv L D m hm
    let d := n * (n - 1) / 2
    let mass (a : ℕ) := ENNReal.ofReal (((Nat.card κ : ℝ) ^ a)⁻¹)
    let shift := L.densityStageLeftEquiv D m hm A
    letI : UniformSpace X := reductionUniformSpace red
    letI : MeasurableSpace X := borel X
    let Prescribed (ν : Measure X) := ∀ k p, ν (K k p) = mass ((k + 1) * d)
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ Prescribed ν ∧
      (∀ τ : Measure X, Prescribed τ → τ = ν) ∧
      (∀ g : X, MeasurePreserving (shift g) ν ν) ∧
      (∀ s : P, ν {x | label (red 0 x) = s} = mass d) ∧
      ν univ = (Nat.card P : ℝ≥0∞) * mass d ∧
      ∀ (physical : Measure X), IsFiniteMeasure physical →
        (∀ g : X, MeasurePreserving (shift g) physical physical) →
        ∀ c : ℝ≥0∞,
          (physical univ = c * ν univ ↔ physical = c • ν) ∧
          ∀ (k : ℕ) (p : Q k), physical (K k p) = c * ν (K k p) ↔ physical = c • ν := by
  classical
  intro A D κ C X Q red K P label d mass shift Prescribed
  let : UniformSpace X := reductionUniformSpace red
  let : MeasurableSpace X := borel X
  obtain ⟨ν, hFinite, hMass, hPrescribedUnique, hLeft, hScaleUnique⟩ :=
    finiteExtension_InvariantBorelMeasureUniqueness F L m hm
  obtain ⟨hResidue, hTotal⟩ := canonicalMeasure_residue_mass F L m hm ν hMass
  exact ⟨ν, hFinite, hMass, hPrescribedUnique, hLeft, hResidue, hTotal, hScaleUnique⟩

end LocalDensityMass.Manuscript.Section08
