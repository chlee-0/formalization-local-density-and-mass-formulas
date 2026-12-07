import LocalDensityMass.Geometry.Smoothening.DeltaLieMap
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open scoped Matrix Kronecker
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Nondegeneracy of the same Gram gives injection on whole Mat_n(A). -/
theorem gramLeftMap_injective : Function.Injective L.gramLeftMap := by
  intro X Y h
  ext i j
  have hc : L.gram.mulVecLin (fun k => X k j)=L.gram.mulVecLin (fun k => Y k j) := by
    funext k
    change (L.gram*X) k j=(L.gram*Y) k j
    exact congrFun (congrFun h k) j
  exact congrFun (L.gramIntegral_injective hc) i

/-- Left Gram multiplication on the same whole integral matrix module. -/
theorem gramLeftMap_det :
    LinearMap.det L.gramLeftMap=L.gram.det^n := by
  classical
  let b := Matrix.stdBasis A (Fin n) (Fin n)
  have hc (X : Matrix (Fin n) (Fin n) A) (i j : Fin n) : b.repr X (i,j)=X i j := by
    change ((Pi.basis (fun _ : Fin n => Pi.basisFun A (Fin n))).reindex
      (Equiv.sigmaEquivProd _ _)).repr ((Matrix.ofLinearEquiv A).symm X) (i,j)=X i j
    simpa only [Module.Basis.repr_reindex_apply,Pi.basis_repr,Pi.basisFun_repr,
      Equiv.sigmaEquivProd_symm_apply] using
      (show ((Matrix.ofLinearEquiv A).symm X) i j=X i j from rfl)
  have hm : LinearMap.toMatrix b b L.gramLeftMap=L.gram ⊗ₖ (1 : Matrix (Fin n) (Fin n) A) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [LinearMap.toMatrix_apply,hc]
    change (L.gram*(Matrix.stdBasis A (Fin n) (Fin n) (k,l))) i j=_
    rw [Matrix.stdBasis_eq_single]
    by_cases h : j=l
    · subst j
      simp [Matrix.kronecker_apply,Matrix.mul_single_apply_same]
    · rw [Matrix.mul_single_apply_of_ne (1 : A) k l i j h]
      simp [Matrix.kronecker_apply,Matrix.one_apply,h]
  rw [← LinearMap.det_toMatrix b,hm,Matrix.det_kronecker]
  simp
end LocalDensityMass.BasedLattice
