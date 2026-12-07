import LocalDensityMass.Lattice.FiniteEtaleBasis
import LocalDensityMass.Foundations.GroupSchemes.InitialAdjoint
import LocalDensityMass.Lattice.GramSmith
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonal

/-! Coefficients of both finite-etale isometry arrays in T0. -/
noncomputable section
open Module
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

/-- Entrywise coefficients use the same finite integral basis. -/
def etaleMatrixCoefficient :=
  fun j => ({
    toFun X i k := (D.finiteEtaleBasis O).coord j (X i k)
    map_add' X Y := by
      ext i k
      change (D.finiteEtaleBasis O).coord j (X i k+Y i k)=
        (D.finiteEtaleBasis O).coord j (X i k)+
          (D.finiteEtaleBasis O).coord j (Y i k)
      exact map_add _ _ _
    map_smul' a X := by
      ext i k
      change (D.finiteEtaleBasis O).coord j (a • X i k)=
        a • (D.finiteEtaleBasis O).coord j (X i k)
      exact map_smul _ _ _
  } : Matrix (Fin n) (Fin n) O →ₗ[A] Matrix (Fin n) (Fin n) A)

/-- Every full matrix is recovered from its integral coefficients. -/
theorem etaleMatrixCoefficient_sum (X : Matrix (Fin n) (Fin n) O) :
    (∑ j,D.finiteEtaleBasis O j •
      (etaleMatrixCoefficient (n:=n) D O j X).map (algebraMap A O))=X := by
  classical
  ext i k
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  change (∑ j,D.finiteEtaleBasis O j*
    algebraMap A O ((D.finiteEtaleBasis O).repr (X i k) j))=X i k
  simpa only [Algebra.smul_def,mul_comm] using (D.finiteEtaleBasis O).sum_repr (X i k)

/-- The integral Gram acts on every coefficient from the left. -/
theorem etaleMatrixCoefficient_gramLeft (j : _) (X : Matrix (Fin n) (Fin n) O) :
    etaleMatrixCoefficient (n:=n) D O j (L.gram.map (algebraMap A O)*X)=
      L.gram*etaleMatrixCoefficient (n:=n) D O j X := by
  ext i k
  change (D.finiteEtaleBasis O).coord j
    (∑ l,algebraMap A O (L.gram i l)*X l k) =
      ∑ l,L.gram i l*(D.finiteEtaleBasis O).coord j (X l k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simpa only [Algebra.smul_def,map_smul,smul_eq_mul,Algebra.algebraMap_self_apply] using
    ((D.finiteEtaleBasis O).coord j).map_smul (L.gram i l) (X l k)

/-- Every right Gram coefficient uses the same scalar map. -/
theorem etaleMatrixCoefficient_gramRight (j : _) (X : Matrix (Fin n) (Fin n) O) :
    etaleMatrixCoefficient (n:=n) D O j (X*L.gram.map (algebraMap A O))=
      etaleMatrixCoefficient (n:=n) D O j X*L.gram := by
  ext i k
  change (D.finiteEtaleBasis O).coord j
    (∑ l,X i l*algebraMap A O (L.gram l k)) =
      ∑ l,(D.finiteEtaleBasis O).coord j (X i l)*L.gram l k
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (X i l),mul_comm ((D.finiteEtaleBasis O).coord j (X i l))]
  simpa only [Algebra.smul_def,map_smul,smul_eq_mul,Algebra.algebraMap_self_apply] using
    ((D.finiteEtaleBasis O).coord j).map_smul (L.gram l k) (X i l)

/-- The whole stored inverse equation supplies the integral adjoint witness. -/
theorem etaleIsometryInitial_gram (p : NaiveOrthogonal.Point L.gram O) :
    L.gram.map (algebraMap A O)*(p.matrix-1)=
      (p.inverse.transpose-1)*L.gram.map (algebraMap A O) := by
  have h := congrArg (fun Z => Z*p.inverse) p.gram_eq
  simp only [Matrix.mul_assoc,p.mul_inverse,Matrix.mul_one] at h
  have ht := congrArg Matrix.transpose h
  have hs : (L.gram.map (algebraMap A O)).transpose=L.gram.map (algebraMap A O) := by
    ext i k
    exact congrArg (algebraMap A O) (congrFun (congrFun L.gram_symmetric.eq i) k)
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hs] at ht
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,ht]

/-- Every coefficient lies in the same T0, with its integral witness. -/
def etaleIsometryInitialEnd (p : NaiveOrthogonal.Point L.gram O) :=
  fun j => (show L.initialEnd from by
    refine ⟨etaleMatrixCoefficient (n:=n) D O j (p.matrix-1),?_⟩
    change ∃ Y : Matrix (Fin n) (Fin n) A,
      L.gram*etaleMatrixCoefficient (n:=n) D O j (p.matrix-1)=Y*L.gram
    refine ⟨etaleMatrixCoefficient (n:=n) D O j (p.inverse.transpose-1),?_⟩
    rw [←L.etaleMatrixCoefficient_gramLeft,←L.etaleMatrixCoefficient_gramRight,
      L.etaleIsometryInitial_gram])

theorem etaleIsometryInitialEnd_matrix (p : NaiveOrthogonal.Point L.gram O) (j : _) :
    (L.etaleIsometryInitialEnd D O p j).val=
      etaleMatrixCoefficient (n:=n) D O j (p.matrix-1) := rfl

/-- The transpose is retained: it is the coefficient of the inverse array. -/
theorem etaleIsometryInitialEnd_adjoint (p : NaiveOrthogonal.Point L.gram O) (j : _) :
    (L.initialAdjoint (L.etaleIsometryInitialEnd D O p j)).val=
      (etaleMatrixCoefficient (n:=n) D O j (p.inverse.transpose-1)).transpose := by
  have h : L.gram*(L.etaleIsometryInitialEnd D O p j).val=
      etaleMatrixCoefficient (n:=n) D O j (p.inverse.transpose-1)*L.gram := by
    rw [L.etaleIsometryInitialEnd_matrix,
      ←L.etaleMatrixCoefficient_gramLeft,←L.etaleMatrixCoefficient_gramRight,
      L.etaleIsometryInitial_gram]
  have ht := congrArg Matrix.transpose h
  have he : L.gram*(L.initialAdjoint (L.etaleIsometryInitialEnd D O p j)).val=
      L.gram*(etaleMatrixCoefficient (n:=n) D O j (p.inverse.transpose-1)).transpose := by
    rw [L.initialAdjoint_gram]
    simpa only [Matrix.transpose_mul,L.gram_symmetric.eq] using ht
  ext i k
  have hc : L.gram.mulVecLin
      (fun l => (L.initialAdjoint (L.etaleIsometryInitialEnd D O p j)).val l k)=
      L.gram.mulVecLin
        (fun l => (etaleMatrixCoefficient (n:=n) D O j (p.inverse.transpose-1)).transpose l k) :=
    funext fun l => congrFun (congrFun he l) k
  exact congrFun (L.gramIntegral_injective hc) i
end LocalDensityMass.BasedLattice
