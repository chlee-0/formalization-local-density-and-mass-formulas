import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.LocalDensity.Dyadic.FirstResiduePoints
import LocalDensityMass.Invariants.StageTranslationCompatibility
import LocalDensityMass.Invariants.GramFibreIdentityComparison
import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity
import LocalDensityMass.LocalDensity.Dyadic.ResiduePointEquivalence
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The common relative measure for the Gram limit and the Cho volume comparison. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open AffineEtaleReduction CategoryTheory FiniteExtension MeasureTheory
  MeasureTheory.Measure Section07 Set TopologicalSpace
open scoped ENNReal NNReal Matrix.Norms.Elementwise

universe u

local instance gramPhysicalPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramPhysicalCharZero : CharZero K := charZero K
local instance gramPhysicalNormedField : NontriviallyNormedField K := normedFieldStructure K
local instance gramPhysicalUltrametric : IsUltrametricDist K := ultrametric K
local instance gramPhysicalProper : ProperSpace K := proper K
local instance gramPhysicalCompactIntegers : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance gramPhysicalDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramPhysicalResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramPhysicalResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramPhysicalAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

section Coefficients

local notation "A" => Integers K
local notation "D" => base K

abbrev gramStableTangent :=
  let ψ : L.stableEnd D →ₗ[A] L.stableForms D := L.stablePsi D
  ↥(LinearMap.ker ψ)

abbrev gramRelativeCoefficient (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (v : Fin (orthogonalDimension n) → gramStableTangent K L) : K :=
  L.gramFibreInvariantEvaluation (L.gramFibreMatrixBasis D m hm)
    L.gramFibreFormsBasis 1 (L.gramFibreIdentityColumns D v)

abbrev gramCanonicalCoefficient (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (v : Fin (orthogonalDimension n) → gramStableTangent K L) : K :=
  algebraMap A K
    (L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v)

def gramDeterminantWeight (a : K) : ℝ≥0∞ := by
  classical
  exact if h : a = 0 then 0 else (distribHaarChar K (Units.mk0 a h) : ℝ≥0∞)

end Coefficients

/-- The physical comparison of the Gram relative-form and Cho coordinate measures. -/
def GramPhysicalComparison (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m) : Prop :=
    let A := Integers K
    let D := base K
    let κ := Residue K
    let C := L.wholeRhoFibreRing D
    let X := C →ₐ[A] A
    let Q (k : ℕ) := C →ₐ[A] CongruenceRing D.uniformizer (k + 1)
    let red (k : ℕ) (x : X) : Q k :=
      (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ (k + 1)})).comp x
    let cylinder (k : ℕ) (p : Q k) := {x : X | red k x = p}
    let d := n * (n - 1) / 2
    let V := Fin d → A
    let W := Fin d → K
    let M := Matrix (Fin n) (Fin n) K
    let T := gramStableTangent K L
    let isometry := (L.densityStagePointEquiv D m hm A).trans
      (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m A)
    let P := affine (A := κ) κ ⟶ L.componentResidueObject D m
    let label := (L.densityFirstResiduePointEquiv D).trans
      (L.densityResiduePointsEquiv D m hm)
    let q := Nat.card κ
    let mass (t : ℕ) := ENNReal.ofReal (((q : ℝ) ^ t)⁻¹)
    let scale : ℝ≥0∞ := ((q : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0)
    let shift := L.densityStageLeftEquiv D m hm A
    letI : UniformSpace X := reductionUniformSpace red
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let μV := addHaarMeasure (⊤ : PositiveCompacts V)
    ∀ (μrel : Measure X) (hFinite : IsFiniteMeasure μrel)
      (hLeft : ∀ g : X, MeasurePreserving (shift g) μrel μrel)
      (k : ℕ) (p : Q k) (chart : V ≃ ↥(cylinder k p))
      (f : W → M) (v : V → Fin d → T)
      (hMeas : Measurable (fun z => (chart z).val))
      (hChart : ∀ z : V, let w : W := fun i => algebraMap A K (z i)
        let g : M := (isometry (chart z).val).matrix.map (algebraMap A K)
        AnalyticAt K f w ∧ f w = g ∧
        (∀ i, fderiv K f w (Pi.single i 1) =
          g * (L.physicalStableMatrixMap D (v z i).val).map (algebraMap A K)) ∧
        ∃ u : Aˣ, L.invariantTopEvaluation D m hm
          (L.integralInvariantTopForm D m hm) (v z) = (u : A) * D.uniformizer ^ ((k + 1) * d))
      (hUp : μrel.restrict (cylinder k p) =
        Measure.map (fun z => (chart z).val)
          (μV.withDensity (fun z => gramDeterminantWeight K (gramRelativeCoefficient K L m hm (v z))))),
      ∃ μcan : Measure X, IsFiniteMeasure μcan ∧
        (∀ g : X, MeasurePreserving (shift g) μcan μcan) ∧
        (∀ (j : ℕ) (a : Q j), μcan (cylinder j a) = mass ((j + 1) * d)) ∧
        (∀ s : P, μcan {x | label (red 0 x) = s} = mass d) ∧
        μcan univ = (Nat.card P : ℝ≥0∞) * mass d ∧
        μcan.restrict (cylinder k p) =
          Measure.map (fun z => (chart z).val)
            (μV.withDensity (fun z => gramDeterminantWeight K (gramCanonicalCoefficient K L m hm (v z)))) ∧
        μrel = scale • μcan

end LocalDensityMass.Manuscript.Section08
