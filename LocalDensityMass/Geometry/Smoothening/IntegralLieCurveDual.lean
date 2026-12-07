import LocalDensityMass.Geometry.Smoothening.IntegralLieCurveEvaluation
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapOperationsBasic
import LocalDensityMass.Geometry.Smoothening.IntegralTangentDerivation

/-! Forward curve-to-cotangent construction.
Lift on the smooth S before evaluating at epsilon. No smoothness
of DualNumber A or group splitting is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct Matrix CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (v w : L.normLattice D.uniformizer i) (m : ℕ)
local notation "Sᶜ" => L.lieCurveRing D i v w
local notation "Bᶜ" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)

/-- The same lift recovers both universal arrays as a point equality. -/
theorem lieCurveAlgebraMap_point :
    NaiveOrthogonal.Point.mapHom L.gram (L.lieCurveAlgebraMap D i v w m)
      (L.universalPoint D m) = L.lieCurvePoint D i v w := by
  have hn := NaiveOrthogonal.represented_natural L.gram
    (L.lieCurveAlgebraMap D i v w m)
    (L.geometricDilatationSourceCoordinateMap D m)
  rw [L.lieCurveAlgebraMap_comparison,NaiveOrthogonal.represented_lift] at hn
  exact hn.symm

/-- Both curve arrays specialize to the identity at0. -/
theorem lieCurvePoint_evalZero :
    NaiveOrthogonal.Point.mapHom L.gram (L.lieCurveEvalZero D i v w)
      (L.lieCurvePoint D i v w) = 1 := by
  let f : Sᶜ →ₐ[A] A := L.lieCurveEvalZero D i v w
  let t := algebraMap (Polynomial A) Sᶜ Polynomial.X
  let P := (L.lieCurveColumns D i v w).map (algebraMap A Sᶜ)
  let E : Matrix (Fin 2) (Fin 2) Sᶜ :=
    Matrix.map (L.lieCurvePolynomial D i v w) (algebraMap (Polynomial A) Sᶜ)
  let Q : Matrix (Fin 2) (Fin n) Sᶜ :=
    (L.lieCurveRows D i v w).map (algebraMap A Sᶜ)
  have ht : f t = 0 := by
    change L.lieCurveEvalZero D i v w
      (algebraMap (Polynomial A) Sᶜ Polynomial.X) = 0
    rw [L.lieCurveEvalZero_coefficient]
    simp
  have hZ : (t • P).map f = 0 := by
    ext a b
    change f (t * P a b) = 0
    rw [map_mul,ht,zero_mul]
  apply NaiveOrthogonal.Point.ext
  · change f.mapMatrix (L.lieCurvePoint D i v w).matrix = 1
    rw [L.lieCurvePoint_matrix,map_sub,map_one]
    change 1 - Matrix.map ((t • P) * E⁻¹ * Q) f = 1
    rw [Matrix.map_mul,Matrix.map_mul,hZ,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  · change f.mapMatrix (L.lieCurvePoint D i v w).inverse = 1
    rw [L.lieCurvePoint_inverse,map_sub,map_one]
    change 1 - Matrix.map ((t • P) * (E⁻¹).transpose * Q) f = 1
    rw [Matrix.map_mul,Matrix.map_mul,hZ,Matrix.zero_mul,Matrix.zero_mul,sub_zero]

/-- Valid smooth S->A naturality yields the entire source counit. -/
theorem lieCurveAlgebraMap_counit :
    (L.lieCurveEvalZero D i v w).comp
      (L.lieCurveAlgebraMap D i v w m) =
        AffineEtaleReduction.counit (A := A) Bᶜ := by
  letI : Algebra.Smooth A Sᶜ := L.lieCurveRing_smooth D i v w
  change (L.lieCurveEvalZero D i v w).comp
    (L.isometryAlgebraMap D m Sᶜ (L.lieCurvePoint D i v w)) = _
  rw [L.isometryAlgebraMap_natural,L.lieCurvePoint_evalZero,
    L.isometryAlgebraMap_one]
  ext b
  rfl

/-- The epsilon map factors through the same smooth curve lift. -/
def lieCurveDualAlgebraMap : Bᶜ →ₐ[A] DualNumber A :=
  (L.lieCurveEvalEpsilon D i v w).comp (L.lieCurveAlgebraMap D i v w m)

/-- Whole fst equality comes from the localized evaluation triangle AFTER lifting. -/
theorem lieCurveDualAlgebraMap_fst :
    (fstHom A A A).comp (L.lieCurveDualAlgebraMap D i v w m) =
      AffineEtaleReduction.counit (A := A) Bᶜ := by
  change ((fstHom A A A).comp (L.lieCurveEvalEpsilon D i v w)).comp
    (L.lieCurveAlgebraMap D i v w m) = _
  rw [L.lieCurveEvalEpsilon_fst,L.lieCurveAlgebraMap_counit]

section ActualCounitAdapter
variable {B : Type u} [CommRing B] [Algebra A B]
  (ε : B →ₐ[A] A) (φ : B →ₐ[A] DualNumber A)
  (hφ : (fstHom A A A).comp φ = ε)

private def originalCurveCounitDerivation :
    letI := ε.toAlgebra
    Derivation A B A := by
  letI := ε.toAlgebra
  exact {
    toLinearMap := {
      toFun := fun b => (φ b).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun a x => by rw [map_smul]; rfl }
    map_one_eq_zero' := by change (φ 1).snd = 0; rw [map_one]; rfl
    leibniz' := fun x y => by
      have hf (b : B) : (φ b).fst = ε b := AlgHom.congr_fun hφ b
      change (φ (x*y)).snd = ε x * (φ y).snd + ε y * (φ x).snd
      rw [map_mul]
      change (φ x).fst * (φ y).snd + (φ x).snd * (φ y).fst = _
      rw [hf,hf,mul_comm _ (ε y)] }

private def originalCurveCotangentFunctional :
    AffineEtaleReduction.IdentityDifferential.Module B ε →ₗ[A] A := by
  letI := ε.toAlgebra
  letI : IsScalarTower A B A :=
    IsScalarTower.of_algebraMap_eq (fun a => (ε.commutes a).symm)
  exact (TensorProduct.isBaseChange B Ω[B⁄A] A).lift
    (originalCurveCounitDerivation ε φ hφ).liftKaehlerDifferential

private theorem originalCurveCotangentFunctional_d (b : B) :
    originalCurveCotangentFunctional ε φ hφ
      (AffineEtaleReduction.IdentityDifferential.d B ε b) = (φ b).snd := by
  letI := ε.toAlgebra
  letI : IsScalarTower A B A :=
    IsScalarTower.of_algebraMap_eq (fun a => (ε.commutes a).symm)
  let δ := originalCurveCounitDerivation ε φ hφ
  change (TensorProduct.isBaseChange B Ω[B⁄A] A).lift δ.liftKaehlerDifferential
    ((TensorProduct.mk B A Ω[B⁄A] 1) (KaehlerDifferential.D A B b)) = _
  exact ((TensorProduct.isBaseChange B Ω[B⁄A] A).lift_eq
    δ.liftKaehlerDifferential (KaehlerDifferential.D A B b)).trans
      (Derivation.liftKaehlerDifferential_comp_D δ b)
end ActualCounitAdapter

/-- Identity-cotangent dual,constructed from the same smooth curve. -/
def lieCurveCotangentDual :
    AffineEtaleReduction.identityDifferential (A := A) Bᶜ →ₗ[A] A := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) Bᶜ) :=
    (L.geometricDilatationStage D m).group
  exact originalCurveCotangentFunctional
    (AffineEtaleReduction.counit (A := A) Bᶜ)
    (L.lieCurveDualAlgebraMap D i v w m)
    (L.lieCurveDualAlgebraMap_fst D i v w m)

/-- Every coordinate differential evaluates to its epsilon coefficient. -/
theorem lieCurveCotangentDual_d (b : Bᶜ) :
    L.lieCurveCotangentDual D i v w m
      (AffineEtaleReduction.IdentityDifferential.d Bᶜ
        (AffineEtaleReduction.counit (A := A) Bᶜ) b) =
      (L.lieCurveDualAlgebraMap D i v w m b).snd := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) Bᶜ) :=
    (L.geometricDilatationStage D m).group
  exact originalCurveCotangentFunctional_d
    (AffineEtaleReduction.counit (A := A) Bᶜ)
    (L.lieCurveDualAlgebraMap D i v w m)
    (L.lieCurveDualAlgebraMap_fst D i v w m) b

/-- The entire curve dual point is the existing tangent-point constructor. -/
theorem lieCurveCotangentDual_coordinates :
    L.integralTangentDualCoordinates D m (L.lieCurveCotangentDual D i v w m) =
      L.lieCurveDualAlgebraMap D i v w m := by
  apply AlgHom.ext
  intro b
  apply TrivSqZeroExt.ext
  · exact (AlgHom.congr_fun (L.lieCurveDualAlgebraMap_fst D i v w m) b).symm
  · exact L.lieCurveCotangentDual_d D i v w m b

/-- This is an equality of points of the same group. -/
theorem lieCurveCotangentDual_point :
    L.integralTangentDualPoint D m (L.lieCurveCotangentDual D i v w m) =
      AffineEtaleReduction.affineMap (L.lieCurveDualAlgebraMap D i v w m) := by
  change AffineEtaleReduction.affineMap
    (L.integralTangentDualCoordinates D m (L.lieCurveCotangentDual D i v w m)) = _
  rw [L.lieCurveCotangentDual_coordinates]

end LocalDensityMass.BasedLattice
