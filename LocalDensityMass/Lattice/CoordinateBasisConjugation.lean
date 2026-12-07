import LocalDensityMass.Foundations.Unipotence.UnitriangularScheme
import LocalDensityMass.Foundations.LinearAlgebra.MatrixConjugationBasic

/-! Scalar change of ordered basis preserves the complete GL group,
both inverse arrays and every scalar map, including zero dimensions/rings. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LoweringBasis
variable {K W : Type u} [Field K] [AddCommGroup W] [Module K W]
  {d N : ℕ} (a : Basis (Fin d) K W) (b : Basis (Fin N) K W)
  (T : Type u) [CommRing T] [Algebra K T]

theorem conjugate_one : conjugate a b T (1 : Matrix (Fin d) (Fin d) T) = 1 := by
  rw [conjugate,Matrix.mul_one,← Matrix.map_mul,← LinearMap.toMatrix_comp]
  simp only [LinearMap.id_comp,LinearMap.toMatrix_id]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem conjugate_mul (M N' : Matrix (Fin d) (Fin d) T) :
    conjugate a b T (M*N') = conjugate a b T M * conjugate a b T N' := by
  have hQP := conjugate_one b a T
  simp only [conjugate,Matrix.mul_one] at hQP
  simp only [conjugate]
  symm
  calc
    _ = (LinearMap.toMatrix a b LinearMap.id).map (algebraMap K T) * M *
        ((LinearMap.toMatrix b a LinearMap.id).map (algebraMap K T) *
          (LinearMap.toMatrix a b LinearMap.id).map (algebraMap K T)) * N' *
            (LinearMap.toMatrix b a LinearMap.id).map (algebraMap K T) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQP]; simp only [Matrix.mul_one,Matrix.mul_assoc]

/-- Recovery of all old coefficients after reversing basis change. -/
theorem conjugate_reverse (M : Matrix (Fin d) (Fin d) T) :
    conjugate b a T (conjugate a b T M) = M := by
  have hQP := conjugate_one b a T
  simp only [conjugate,Matrix.mul_one] at hQP
  simp only [conjugate]
  calc
    _ = ((LinearMap.toMatrix b a LinearMap.id).map (algebraMap K T) *
        (LinearMap.toMatrix a b LinearMap.id).map (algebraMap K T)) * M *
          ((LinearMap.toMatrix b a LinearMap.id).map (algebraMap K T) *
            (LinearMap.toMatrix a b LinearMap.id).map (algebraMap K T)) := by
      simp only [Matrix.mul_assoc]
    _ = M := by rw [hQP]; simp

/-- Both arrays give a GL point after change of basis. -/
def pointConjugate (x : NaiveOrthogonal.Point (0 : Matrix (Fin d) (Fin d) K) T) :
    NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) T where
  matrix := conjugate a b T x.matrix
  inverse := conjugate a b T x.inverse
  mul_inverse := by rw [← conjugate_mul,x.mul_inverse,conjugate_one]
  inverse_mul := by rw [← conjugate_mul,x.inverse_mul,conjugate_one]
  gram_eq := by simp

/-- Genuine whole GL point group hom, not just a field-matrix assignment. -/
def pointConjugateHom : NaiveOrthogonal.Point (0 : Matrix (Fin d) (Fin d) K) T →*
    NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) T where
  toFun := pointConjugate a b T
  map_one' := by apply NaiveOrthogonal.Point.ext <;> exact conjugate_one a b T
  map_mul' x y := by apply NaiveOrthogonal.Point.ext <;> exact conjugate_mul a b T _ _
end LocalDensityMass.LoweringBasis
