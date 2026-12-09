import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints
import LocalDensityMass.Foundations.Unipotence.UnitriangularCoordinateFactor

/-! Scalar-point matrices of the same coaction and ordered basis
retain both inverse arrays and the whole group law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LoweringBasis
variable {k K T : Type u} [CommRing k] [CommRing K] [CommRing T]
  [Algebra k T] [Algebra K T] {n : ℕ}

/-- Zero Gram is GL: changing its base label retains both full arrays. -/
def zeroBaseHom : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T →*
    NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) K) T where
  toFun x := ⟨x.matrix,x.inverse,x.mul_inverse,x.inverse_mul,by simp⟩
  map_one' := by apply NaiveOrthogonal.Point.ext <;> rfl
  map_mul' x y := by apply NaiveOrthogonal.Point.ext <;> rfl
end LocalDensityMass.LoweringBasis

namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
  (K : Type u) [Field K] [Algebra k K]
  {N : ℕ} (b : Basis (Fin N) K (K ⊗[k] carrier (k := k) R))
  (T : Type u) [CommRing T] [Algebra K T] [Algebra k T] [IsScalarTower k K T]

/-- Scalar specialization of both universal GL arrays. -/
theorem geometricGLPoint_evaluate (f : K ⊗[k] R →ₐ[K] T) :
    (geometricGLPoint (k := k) R K b).map 0 f =
      LoweringBasis.pointConjugate ((basis (k := k) R).baseChange K) b T
        (LoweringBasis.zeroBaseHom
          (matrixPoint (k := k) R T (affineMap
            ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight)))) := by
  let q : R →ₐ[k] T := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hn := matrixPoint_natural (k := k) R R q (𝟙 _)
  have he : pointsMap R q (𝟙 _) = affineMap q := by
    change affineMap q ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [he] at hn
  apply NaiveOrthogonal.Point.ext
  · change (LoweringBasis.conjugate _ b (K ⊗[k] R) _).map f =
      LoweringBasis.conjugate _ b T (matrixPoint (k := k) R T (affineMap q)).matrix
    rw [LoweringBasis.conjugate_map,hn]
    rfl
  · change (LoweringBasis.conjugate _ b (K ⊗[k] R) _).map f =
      LoweringBasis.conjugate _ b T (matrixPoint (k := k) R T (affineMap q)).inverse
    rw [LoweringBasis.conjugate_map,hn]
    rfl

local instance geometricLeftGroup : GrpObj (affine (A := K) (K ⊗[k] R)) :=
  LeftTensorGroup.groupObject (k := k) R K

/-- All-algebra group hom: whole pullback points, same matrices. -/
def geometricMatrixHom : (affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) →*
    NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) T :=
  (LoweringBasis.pointConjugateHom ((basis (k := k) R).baseChange K) b T).comp
    ((LoweringBasis.zeroBaseHom).comp
      ((matrixRepresentation (k := k) R T).comp
        (LeftTensorGroup.points (k := k) R K T).toMonoidHom))

/-- Full receiving-coordinate equation identifying the genuine group hom. -/
theorem geometricMatrixHom_coordinates (p : affine (A := K) T ⟶ affine (A := K) (K ⊗[k] R)) :
    geometricMatrixHom (k := k) R K b T p =
      (geometricGLPoint (k := k) R K b).map 0 (coordinates (K ⊗[k] R) p) := by
  rw [geometricGLPoint_evaluate]
  change LoweringBasis.pointConjugate _ b T (LoweringBasis.zeroBaseHom
    (matrixPoint (k := k) R T (LeftTensorGroup.points (k := k) R K T p))) = _
  rw [LeftTensorGroup.points_coordinates]
end LocalDensityMass.AffineFiniteCoordinate
