import LocalDensityMass.Foundations.OrthogonalGroups.RadicalComplementCorrection
import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizerInclusion
import LocalDensityMass.Foundations.Representations.FixedVectorMatrixLift

/-! Square-zero isometry lifts for the same fixed-radical quotient.
The full odd coordinate ring is not asserted smooth. -/
noncomputable section
open Matrix Module TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section Congruent
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q C : QuadraticForm B V) (ℓ : V →ₗ[B] B)

/-- Congruent forms give congruent entire auxiliary matrices. -/
theorem augmentedPolar_matrix_quotient_eq (I : Ideal B) (hE : ∀ x, (C-Q) x ∈ I) :
    (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ C)).map (Ideal.Quotient.mk I) =
      (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).map (Ideal.Quotient.mk I) := by
  apply Matrix.ext
  intro i j
  have hp := congrArg (fun M => M i j) (polar_matrix_quotient_eq b Q C I hE)
  simp only [Matrix.map_apply,LinearMap.BilinForm.toMatrix_apply] at hp
  simp only [Matrix.map_apply,LinearMap.BilinForm.toMatrix_apply,
    augmentedPolar_apply,map_add,hp]

/-- No localized/nondegeneracy certificate: congruence and nilpotent quotient
lift the same auxiliary determinant unit to the pulled-back form. -/
theorem augmentedPolar_det_isUnit_of_congruent (I : Ideal B) (hI : I^2=⊥)
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (hE : ∀ x, (C-Q) x ∈ I) :
    IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ C)).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply NaiveOrthogonal.matrix_isUnit_of_quotient I ⟨2,hI⟩
  rw [augmentedPolar_matrix_quotient_eq b Q C ℓ I hE]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd : Ideal.Quotient.mk I (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det =
      ((LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).map (Ideal.Quotient.mk I)).det :=
    RingHom.map_det (Ideal.Quotient.mk I) _
  exact hd ▸ hQ.map (Ideal.Quotient.mk I)
end Congruent

variable {k V B : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Module.Free k V] [CommRing B] [Algebra k B]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- A fixed-vector quadratic quotient point lifts on every algebra.
All vectors/diagonals, both inverse matrices, fixed vector and entire quotient retained. -/
theorem exists_fixed_quadratic_lift_squareZero (hQr : Q r₀ ≠ 0)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀})
    (I : Ideal B) (hI : I^2=⊥) (g : fixedPointGroup b Q r₀ (B ⧸ I)) :
    ∃ y : fixedPointGroup b Q r₀ B, fixedPointMap b Q r₀ (Ideal.Quotient.mkₐ k I) y = g := by
  classical
  obtain ⟨ℓ,hℓ,_hnd⟩ := exists_polar_complement b Q r₀ hQr hker
  have hr : r₀ ≠ 0 := by
    intro h; apply hQr; rw [h,map_zero]
  obtain ⟨y,hy,hyinv,hyfix,hyE⟩ := exists_fixed_linear_lift_squareZero b Q r₀ hr I hI g
  let q := Ideal.Quotient.mkₐ k I
  let bt := b.baseChange B
  let Qt := ScalarExtension.quadratic (T := B) Q
  let rt := (1 : B) ⊗ₜ[k] r₀
  let ell := scalarFunctional (B := B) ℓ
  let P := Matrix.toLin bt bt y.matrix
  let C := Qt.comp P
  let E := C-Qt
  have hfix : P rt = rt := hyfix
  have hrQt : rt ∈ LinearMap.ker Qt.polarBilin := by
    rw [scalar_polar_kernel_eq_line Q r₀ hker]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hCr : rt ∈ LinearMap.ker C.polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change Qt (P (rt+x))-Qt (P rt)-Qt (P x)=0
    rw [map_add,hfix]
    exact LinearMap.congr_fun hrQt (P x)
  have hEr : E rt=0 ∧ ∀ x, E.polarBilin rt x=0 :=
    fixed_linear_quadratic_defect Qt rt P hfix hrQt
  have hE : ∀ x, E x ∈ I := hyE
  have hell : ell rt=1 := scalarFunctional_normalized r₀ ℓ hℓ
  have hQt : IsUnit (LinearMap.BilinForm.toMatrix bt (augmentedPolar ell Qt)).det :=
    augmentedPolar_det_isUnit_scalar (B := B) b Q r₀ ℓ hℓ hker
  have hC : IsUnit (LinearMap.BilinForm.toMatrix bt (augmentedPolar ell C)).det :=
    augmentedPolar_det_isUnit_of_congruent bt Qt C ell I hI hQt hE
  let N := radicalDefectCorrection bt C rt ell E
  let R := 1-N
  let S := 1+N
  have hRS : R*S=1 ∧ S*R=1 := radicalDefectCorrection_inverse bt C rt ell I hI E hE
  have hR : R.map q=1 := radicalDefectCorrection_reduction bt C rt ell I E hE
  have hcorr := squareZero_radicalDefectCorrection bt C rt ell I hI hC hell hCr E hE hEr.1 hEr.2
  have hRfix : Matrix.toLin bt bt R rt=rt := hcorr.1
  let Z := y.matrix*R
  have hZ : Z.map q = g.val.val.matrix := by
    rw [Matrix.map_mul,hR,Matrix.mul_one,hy]
  let z : NaiveOrthogonal.Point (0 : Matrix (Fin r) (Fin r) k) B :=
    { matrix := Z
      inverse := S*y.inverse
      mul_inverse := by
        change (y.matrix*R)*(S*y.inverse)=1
        calc
          (y.matrix*R)*(S*y.inverse)=y.matrix*(R*S)*y.inverse := by noncomm_ring
          _ = 1 := by rw [hRS.1,Matrix.mul_one,y.mul_inverse]
      inverse_mul := by
        change (S*y.inverse)*(y.matrix*R)=1
        calc
          (S*y.inverse)*(y.matrix*R)=S*(y.inverse*y.matrix)*R := by noncomm_ring
          _ = 1 := by rw [y.inverse_mul,Matrix.mul_one,hRS.2]
      gram_eq := by simp }
  have hzQ : ∀ x, Qt (Matrix.toLin bt bt z.matrix x)=Qt x := by
    intro x
    change Qt (Matrix.toLin bt bt (y.matrix*R) x)=Qt x
    rw [Matrix.toLin_mul bt bt bt,LinearMap.comp_apply]
    change C (Matrix.toLin bt bt R x)=Qt x
    rw [hcorr.2]
    change C x-(C x-Qt x)=Qt x
    abel
  have hzfix : NaiveOrthogonal.linearEquiv 0 bt z rt=rt := by
    change Matrix.toLin bt bt (y.matrix*R) rt=rt
    rw [Matrix.toLin_mul bt bt bt,LinearMap.comp_apply,hRfix]
    exact hfix
  let zFull : pointGroup b Q B := by
    refine ⟨z,?_⟩
    change ∀ x : B ⊗[k] V, Qt (Matrix.toLin bt bt z.matrix x)=Qt x
    exact hzQ
  let zQ : fixedPointGroup b Q r₀ B := by
    refine ⟨zFull,?_⟩
    change NaiveOrthogonal.linearEquiv 0 bt z rt=rt
    exact hzfix
  refine ⟨zQ,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply NaiveOrthogonal.Point.ext
  · exact hZ
  · have hzI := (fixedPointMap b Q r₀ q zQ).val.val.mul_inverse
    change Z.map q * (fixedPointMap b Q r₀ q zQ).val.val.inverse=1 at hzI
    rw [hZ] at hzI
    rw [← Matrix.one_mul ((fixedPointMap b Q r₀ q zQ).val.val.inverse),← g.val.val.inverse_mul,
      Matrix.mul_assoc,hzI,Matrix.mul_one]

/-- Formal smoothness of the same fixed-vector coordinate quotient. -/
theorem fixedRing_formallySmooth (hQr : Q r₀ ≠ 0)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    Algebra.FormallySmooth k (FixedRadicalRing b Q r₀) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  obtain ⟨y,hy⟩ := exists_fixed_quadratic_lift_squareZero b Q r₀ hQr hker I hI
    (fixedRepresented b Q r₀ f)
  refine ⟨(fixedRepresented b Q r₀).symm y,?_⟩
  apply (fixedRepresented b Q r₀).injective
  rw [fixedRepresented_natural,Equiv.apply_symm_apply,hy]

/-- Quotient finite presentation plus all-algebra lifting. -/
theorem fixedRing_smooth (hQr : Q r₀ ≠ 0)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    Algebra.Smooth k (FixedRadicalRing b Q r₀) :=
  ⟨fixedRing_formallySmooth b Q r₀ hQr hker,fixedFinitePresentation b Q r₀⟩
end LocalDensityMass.QuadraticOrthogonal
