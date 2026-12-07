import LocalDensityMass.Foundations.LatticeTheory.ModularNormalization
import LocalDensityMass.Lattice.JordanRanks
import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private def originalJordanAmbientBasis :
    let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
    Module.Basis (Σ j : J.index,Fin (J.rank j)) A (Fin n → A) := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  exact (Pi.basis (fun j : J.index => Pi.basisFun A (Fin (J.rank j)))).map
    J.decomposition.assembly

private theorem originalJordanAmbientBasis_Gram :
    let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
    LinearMap.BilinForm.toMatrix (L.originalJordanAmbientBasis D) L.h =
      Matrix.blockDiagonal' (fun j : J.index => (J.decomposition.block j).gram) := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  ext ⟨j,i⟩ ⟨k,l⟩
  simp only [LinearMap.BilinForm.toMatrix_apply,originalJordanAmbientBasis,
    Module.Basis.map_apply,Pi.basis_apply]
  by_cases h : j=k
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq,J.decomposition.restriction]
    simp [J,LocalDensityMass.BasedLattice.h,Pi.basisFun_apply]
  · rw [Matrix.blockDiagonal'_apply_ne
      (fun j : J.index => (J.decomposition.block j).gram) (k := j) (k' := k) i l h]
    exact J.decomposition.orthogonal j k h _ _

/-- Value of the same Gram from its Jordan blocks.
No caller Jordan splitting,basis,rank or determinant certificate is assumed. -/
theorem gram_jordan_addVal :
    let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
    IsDiscreteValuationRing.addVal A L.gram.det =
      ((∑ j : J.index,J.scale j * J.rank j) : ℕ∞) := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  let b := L.originalJordanAmbientBasis D
  let b0 := Pi.basisFun A (Fin n)
  let e := b.indexEquiv b0
  let bf := b.reindex e
  let C := b0.toMatrix bf
  have hCunit : IsUnit C.det := by
    simpa [C,LinearMap.toMatrix_id_eq_basis_toMatrix] using
      (LinearEquiv.refl A (Fin n → A)).isUnit_det bf b0
  have hCzero : IsDiscreteValuationRing.addVal A C.det=0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hCunit
  change IsDiscreteValuationRing.addVal A (b0.toMatrix bf).det=0 at hCzero
  have hstd : LinearMap.BilinForm.toMatrix b0 L.h=L.gram := by
    ext i j
    simp [b0,LocalDensityMass.BasedLattice.h,Pi.basisFun_apply]
  have hreindex : LinearMap.BilinForm.toMatrix bf L.h =
      Matrix.reindex e e (LinearMap.BilinForm.toMatrix b L.h) := by
    ext i j
    simp [bf,LinearMap.BilinForm.toMatrix_apply,Matrix.reindex_apply]
  have hdet : (LinearMap.BilinForm.toMatrix bf L.h).det =
      (LinearMap.BilinForm.toMatrix b L.h).det := by
    rw [hreindex,Matrix.det_reindex_self]
  have hc := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b0 bf L.h
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hstd,hdet] at hd
  have hv := congrArg (IsDiscreteValuationRing.addVal A) hd
  simp only [IsDiscreteValuationRing.addVal_mul,hCzero,zero_add,add_zero] at hv
  rw [L.originalJordanAmbientBasis_Gram D,Matrix.det_blockDiagonal'] at hv
  have hblock (j : J.index) :
      IsDiscreteValuationRing.addVal A (J.decomposition.block j).gram.det =
        ((J.scale j*J.rank j):ℕ∞) := by
    let P := (J.modular j).presentation D.uniformizer_irreducible.ne_zero
    have hfac := P.normalized_det D.uniformizer_irreducible.ne_zero
    change (J.decomposition.block j).gram.det =
      D.uniformizer^(J.scale j*J.rank j)*P.primitive.det at hfac
    have hi := congrArg Matrix.det P.inverse_mul
    rw [Matrix.det_mul,Matrix.det_one] at hi
    have hu : IsUnit P.primitive.det :=
      isUnit_iff_dvd_one.mpr ⟨P.inverse.det,by simpa only [mul_comm] using hi.symm⟩
    obtain ⟨u,hu⟩ := hu
    apply IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible
      (J.scale j*J.rank j)
    rw [hfac,← hu]
    ring
  have hprod (s : Finset J.index) :
      IsDiscreteValuationRing.addVal A (∏ j∈s,(J.decomposition.block j).gram.det) =
        ∑ j∈s,IsDiscreteValuationRing.addVal A (J.decomposition.block j).gram.det := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,IsDiscreteValuationRing.addVal_mul,ih]
  rw [hprod] at hv
  simpa only [hblock,Nat.cast_sum] using hv

/-- Intrinsic occurring-scale sum, with all ranks derived from grouped blocks. -/
theorem gram_jordan_addVal_intrinsic :
    IsDiscreteValuationRing.addVal A L.gram.det =
      ((∑ s∈L.jordanScales D,L.jordanRank D s * s) : ℕ∞) := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.gram_jordan_addVal D]
  rw [L.jordanScales_eq D J.toFiniteModularAssembly]
  change (∑ j:J.index,(J.scale j : ℕ∞)*(J.rank j : ℕ∞)) =
    ∑ s∈Finset.univ.image J.scale,(L.jordanRank D s : ℕ∞)*(s : ℕ∞)
  rw [Finset.sum_image (fun a _ b _ h => J.scale_injective h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.jordanRank_eq_block D J j,mul_comm]
end LocalDensityMass.BasedLattice
