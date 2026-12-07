import LocalDensityMass.LocalDensity.Dyadic.DyadicSmoothModelCoframe
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPhysicalComparison

/-! The integral determinant on the left-trivialized Cho tangent columns
in the comparison of forms in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open AffineEtaleReduction AlgebraicGeometry CategoryTheory FiniteExtension MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Elementwise CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

section IntegralColumns

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance choCoframeColumnsStableEnd : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance choCoframeColumnsStableForms : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

local notation "T" => choStableTangent L D
local notation "d" => n * (n - 1) / 2
local notation "π" => D.uniformizer

/-- Scaling a column in the integral tangent lattice by the cylinder depth. -/
abbrev gramCoframeScale (r : ℕ) (v : T) : T :=
  (π ^ r : A) • v

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance choCoframeColumnsGroup : GrpObj (affine (A := A) B) :=
  (L.geometricDilatationStage D m).group

private def gramIntegralTangentBasis : Module.Basis (Fin d) A T :=
  (L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.map
    (L.cotangentKernelEquiv D m hm)

private theorem gramIntegralTangentEval (v : Fin d → T) :
    L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v =
      (gramIntegralTangentBasis L D m hm).det v := by
  classical
  rw [L.invariantTopEvaluation_form D m hm, Module.Basis.det_apply]
  apply congrArg (Matrix.det : Matrix (Fin d) (Fin d) A → A)
  funext i j
  change _ = ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.map
    (L.cotangentKernelEquiv D m hm)).repr (v j) i
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply,
    L.cotangentKernelEquiv_symm D m hm, Module.Basis.dualBasis_repr]

/-- A basis of the integral tangent lattice scaled by the cylinder
depth has the required evaluation against the invariant generator. -/
theorem gramCoframe_scaledBasis (r : ℕ) (b : Module.Basis (Fin d) A T) :
    ∃ a : Aˣ, L.invariantTopEvaluation D m hm
      (L.integralInvariantTopForm D m hm) (fun j => gramCoframeScale L D r (b j)) =
        (a : A) * π ^ (r * d) := by
  classical
  let c := gramIntegralTangentBasis L D m hm
  have hunit := c.isUnit_det b
  refine ⟨hunit.unit, ?_⟩
  rw [gramIntegralTangentEval L D m hm]
  change c.det (fun j => (π ^ r : A) • b j) = _
  rw [c.det.map_smul_univ (fun _ => π ^ r) (fun j => b j),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_mul,
    hunit.unit_spec, mul_comm]

end IntegralColumns

local instance choCoframeColumnsPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choCoframeColumnsCharZero : CharZero K := charZero K
local instance choCoframeColumnsNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choCoframeColumnsUltrametric : IsUltrametricDist K := ultrametric K
local instance choCoframeColumnsProper : ProperSpace K := proper K
local instance choCoframeColumnsDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choCoframeColumnsFintype : Fintype (Residue K) := residueFintype K
local instance choCoframeColumnsCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choCoframeColumnsComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "A" => Integers K
local notation "D" => base K
local notation "d" => orthogonalDimension n
local notation "T" => gramStableTangent K L

/-- The Haar weight is constant on a scaled integral coframe, with exactly
the relative-form factor q^N and the cylinder depth factor. -/
theorem gramCoframe_relativeWeight_scaledBasis (r : ℕ) (b : Module.Basis (Fin d) A T) :
    gramDeterminantWeight K
      (gramRelativeCoefficient K L m hm (fun j => gramCoframeScale L D r (b j))) =
      (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ (r * d))⁻¹) := by
  let v : Fin d → T := fun j => gramCoframeScale L D r (b j)
  obtain ⟨a, ha⟩ := gramCoframe_scaledBasis L D m hm r b
  have hCan : determinantHaarWeight (choCanonicalCoefficient L D m hm v) =
      ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ (r * d))⁻¹) := by
    change determinantHaarWeight (algebraMap A K (L.invariantTopEvaluation D m hm
      (L.integralInvariantTopForm D m hm) v)) = _
    rw [show L.invariantTopEvaluation D m hm
      (L.integralInvariantTopForm D m hm) v = (a : A) * (DyadicBase.uniformizer D) ^ (r * d)
      from ha]
    exact integralCoframeWeight D (r * d) a
  change determinantHaarWeight (choRelativeCoefficient L D m hm v) = _
  exact (choRelativeWeight_eq L D m hm v).trans (congrArg
    (fun a : ℝ≥0∞ =>
      (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞) * a)
    hCan)

end LocalDensityMass.Manuscript.Section08
