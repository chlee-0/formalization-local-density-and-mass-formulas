import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicSmoothModelMeasureBase
import LocalDensityMass.Invariants.GlobalCoordinateHaarMeasure

/-! The canonical measure counts the terminal residue points. -/

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal

namespace LocalDensityMass.Manuscript.Section08

open AffineEtaleReduction FiniteExtension Section07

universe u

local instance residueMass_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance residueMass_charZero : CharZero F := FiniteExtension.charZero F
local instance residueMass_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance residueMass_ultrametric : IsUltrametricDist F := ultrametric F
local instance residueMass_proper : ProperSpace F := proper F
local instance residueMass_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance residueMass_residueFintype : Fintype (Residue F) := residueFintype F
local instance residueMass_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance residueMass_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- Relabel the canonical coordinate Haar cylinders by the special
fibre and sum the depth-one masses. -/
theorem canonicalMeasure_residue_mass
    (hm : L.geometricDilatationStage_identityDefect (base F) 0 ≤ m) :
    let A := Integers F
    let D := base F
    let κ := Residue F
    let X := L.wholeRhoFibreRing D →ₐ[A] A
    let red := smoothModelReduction L D
    let Points := affine (A := κ) κ ⟶ L.componentResidueObject D m
    let label := smoothModelResidueLabelEquiv L D m hm
    let d := n * (n - 1) / 2
    let mass (a : ℕ) := ENNReal.ofReal (((Nat.card κ : ℝ) ^ a)⁻¹)
    letI : UniformSpace X := reductionUniformSpace red
    letI : MeasurableSpace X := borel X
    ∀ (ν : Measure X), (∀ k p, ν {x | red k x = p} = mass ((k + 1) * d)) →
      (∀ s : Points, ν {x | label (red 0 x) = s} = mass d) ∧
      ν univ = (Nat.card Points : ℝ≥0∞) * mass d := by
  intro A D κ X red Points label d mass
  let : UniformSpace X := reductionUniformSpace red
  let : MeasurableSpace X := borel X
  intro ν hMass
  refine ⟨?_, ?_⟩
  · intro s
    have sameCylinder : {x : X | label (red 0 x) = s} = {x : X | red 0 x = label.symm s} :=
      Set.ext fun _ => label.eq_symm_apply.symm
    rw [sameCylinder]
    simpa only [Nat.zero_add, one_mul] using hMass 0 (label.symm s)
  · obtain ⟨_, _, _, _, hTotal, hUnique⟩ :=
      finiteExtension_GlobalCoordinateHaarMeasure F L m hm
    have hCard : Nat.card (L.wholeRhoFibreRing D →ₐ[A]
        CongruenceRing D.uniformizer (0 + 1)) = Nat.card Points := Nat.card_congr label
    rw [hUnique ν hMass, hTotal, hCard]

end LocalDensityMass.Manuscript.Section08
