import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointNaturalityBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Foundations.Representations.TerminalResidueScalarAction

/-! The same terminal receiving quotient operators as whole quadratic
points, in the residual basis. Both inverse arrays are retained. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance terminalQuadraticPointModule : Module κ (L.Residual D i) := L.residualModule D i
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
variable [IsAdicComplete (maximalIdeal A) A] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
variable [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]

/-- Quotient hom and entire Q give the orthogonal group hom. -/
def terminalResidualOrthogonalHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  refine {
    toFun := fun p => ⟨L.terminalResidueTensorEquiv D i m hm p,
      L.terminalResidueTensorEquiv_quadratic D i m hm p⟩
    map_one' := ?_
    map_mul' := ?_ }
  · apply Subtype.ext
    exact (L.terminalResidueTensorHom D i m hm (T := T)).map_one
  · intro p q
    apply Subtype.ext
    exact (L.terminalResidueTensorHom D i m hm (T := T)).map_mul p q

/-- Same whole quotient isometry as the TWO-array quadratic point hom. -/
def terminalResidualQuadraticPointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) T).symm.toMonoidHom.comp (L.terminalResidualOrthogonalHom D i m hm)

/-- Equality with the isometry-to-point constructor. -/
theorem terminalResidualQuadraticPointHom_isometryPoint
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidualQuadraticPointHom D i m hm (T := T) p =
      QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        (L.terminalResidueTensorIsometry D i m hm p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rfl

/-- Every forward coefficient is the same receiving quotient action. -/
theorem terminalResidualQuadraticPointHom_matrix
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.terminalResidualQuadraticPointHom D i m hm (T := T) p).val.matrix =
      LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange T)
        ((L.residualQuadraticBasis D i).baseChange T)
        (L.terminalResidueTensorEquiv D i m hm p).toLinearMap := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rfl

/-- Every inverse coefficient is the inverse quotient operator. -/
theorem terminalResidualQuadraticPointHom_inverse
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.terminalResidualQuadraticPointHom D i m hm (T := T) p).val.inverse =
      LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange T)
        ((L.residualQuadraticBasis D i).baseChange T)
        (L.terminalResidueTensorEquiv D i m hm p).symm.toLinearMap := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rfl

/-- The point recovers the entire receiving residual quotient operator. -/
theorem terminalResidualQuadraticPointHom_linear
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T)
      (L.terminalResidualQuadraticPointHom D i m hm p).val =
        L.terminalResidueTensorEquiv D i m hm p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact QuadraticOrthogonal.isometryPoint_linear (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.terminalResidueTensorIsometry D i m hm p)

/-- Inverse points retain both arrays in the group. -/
theorem terminalResidualQuadraticPointHom_inv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidualQuadraticPointHom D i m hm (T := T) p⁻¹ =
      (L.terminalResidualQuadraticPointHom D i m hm p)⁻¹ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact map_inv (L.terminalResidualQuadraticPointHom D i m hm (T := T)) p
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance terminalQuadraticNaturalModule : Module κ (L.Residual D i) := L.residualModule D i
variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra A T] [Algebra κ T] [Algebra A U] [Algebra κ U]
  [tT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
  [tU : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ U]

/-- Every coefficient in the universal comparison follows scalar maps. -/
theorem terminalResidueScalarComparison_natural (φ : T →ₐ[κ] U)
    (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueScalarComparison D i (ScalarExtension.map φ z) =
      ScalarExtension.map (φ.restrictScalars A) (L.terminalResidueScalarComparison D i z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x => rfl

variable [IsAdicComplete (maximalIdeal A) A] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
variable [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]
  [Algebra (L.geometricDilatationStage D m).carrier U]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier U]

/-- Entire comparison square for the same receiving quotient action. -/
theorem terminalResidueTensorEquiv_comparison
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueScalarComparison D i (L.terminalResidueTensorEquiv D i m hm p z) =
      L.terminalScalarResidualTensorEquiv D m hm i p
        (L.terminalResidueScalarComparison D i z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change (L.terminalResidueScalarComparison D i) ((L.terminalResidueScalarComparison D i).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- Compatible R_m scalar maps intertwine every residual quotient vector. -/
theorem terminalResidueTensorEquiv_natural (φ : T →ₐ[κ] U)
    (hR : ∀ s : (L.geometricDilatationStage D m).carrier,
      φ (algebraMap (L.geometricDilatationStage D m).carrier T s) =
        algebraMap (L.geometricDilatationStage D m).carrier U s)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ScalarExtension.map φ (L.terminalResidueTensorEquiv D i m hm p z) =
      L.terminalResidueTensorEquiv D i m hm p (ScalarExtension.map φ z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let ψ : T →ₐ[(L.geometricDilatationStage D m).carrier] U :=
    { φ.toRingHom with commutes' := hR }
  apply (L.terminalResidueScalarComparison D (T := U) i).injective
  rw [L.terminalResidueScalarComparison_natural, L.terminalResidueTensorEquiv_comparison,
    L.terminalResidueTensorEquiv_comparison, L.terminalResidueScalarComparison_natural]
  exact TensorActionScalarChange.action_natural (L.terminalIntrinsicResidualTensorEquiv D m hm i p) ψ _

/-- Both matrix arrays commute with every compatible coefficient map. -/
theorem terminalResidualQuadraticPointHom_natural (φ : T →ₐ[κ] U)
    (hR : ∀ s : (L.geometricDilatationStage D m).carrier,
      φ (algebraMap (L.geometricDilatationStage D m).carrier T s) =
        algebraMap (L.geometricDilatationStage D m).carrier U s)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D i) (L.residualQuadratic D i) φ
        (L.terminalResidualQuadraticPointHom D i m hm (T := T) p) =
      L.terminalResidualQuadraticPointHom D i m hm (T := U) p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact QuadraticOrthogonal.isometryPoint_natural (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) φ (L.terminalResidueTensorIsometry D i m hm p)
    (L.terminalResidueTensorIsometry D i m hm p)
    (L.terminalResidueTensorEquiv_natural D i m hm φ hR p)
end LocalDensityMass.BasedLattice
