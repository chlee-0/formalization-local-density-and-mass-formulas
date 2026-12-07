import LocalDensityMass.Geometry.WallForm.WallMinimumBlock
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflectionPointBasic

/-! The unary Wall block is the retained integral reflection.
Whole point/inverse/scalar laws are obtained from coefficient equations. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix Module
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CharZero A] {n : ℕ} (L : BasedLattice A F n)
variable (π : A) (s : ℕ) (hπ : π ≠ 0)

/-- Whole unary block comparison, including B_s/normalized A-unit and point. -/
theorem wallUnary_reflection (g : NaiveOrthogonal.Point L.gram A)
    (W : Matrix (Fin n) (Fin 1) A) (E : Matrix (Fin 1) (Fin 1) A)
    (Y : Matrix (Fin 1) (Fin n) A) (hE : IsUnit E.det)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^s})
    (hC : L.integralWallBlockC g W=π^s • E)
    (hY : (L.integralWallBlockZ g W).transpose*L.gram=π^s • Y) :
    ∃ v : L.normLattice π s, ∃ hv : IsUnit (L.integralQValue π s v),
      (v : Fin n → A)=(fun i => L.integralWallBlockZ g W i 0) ∧
      L.integralQValue π s v=E 0 0 ∧
      L.integralWallBlockPoint π s hπ g W E Y hE hC hY=L.integralReflectionNaivePoint π s hπ v hv := by
  let z := L.wallImage g (fun i => W i 0)
  have hz : ∀ i, z.val i=L.integralWallBlockZ g W i 0 := by
    intro i
    rw [wallImage_val]
    rfl
  have he : IsUnit (E 0 0) := by simpa [Matrix.det_fin_one] using hE
  have hchi : L.wallForm g z z=π^s*E 0 0 := by
    rw [← L.integralWallBlockC_wallForm g W 0 0,hC]
    rfl
  have hn := L.wallMinimum_line_norm π g s hs z (E 0 0) hchi
  let v : L.normLattice π s := ⟨z.val,hn.1⟩
  have hq : L.integralQValue π s v=E 0 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0) (pow_ne_zero s hπ))
    rw [L.integralQValue_spec]
    exact hn.2
  have hv : IsUnit (L.integralQValue π s v) := hq.symm ▸ he
  have hcoeff (x : Fin n → A) :
      (E⁻¹*ᵥ (Y*ᵥ x)) 0=L.reflectionCoefficient π s hπ v hv x := by
    have hi : E 0 0*(E⁻¹*ᵥ (Y*ᵥ x)) 0=(Y*ᵥ x) 0 := by
      have hm := congrArg (fun M : Matrix (Fin 1) (Fin 1) A => (M*ᵥ (Y*ᵥ x)) 0)
        (Matrix.mul_nonsing_inv E hE)
      change ((E*E⁻¹)*ᵥ (Y*ᵥ x)) 0=(1*ᵥ (Y*ᵥ x)) 0 at hm
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hm
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hm
    have hr : π^s*(Y*ᵥ x) 0=L.h v x := by
      calc
        _ = ((π^s • Y)*ᵥ x) 0 := by rw [Matrix.smul_mulVec]; rfl
        _ = (((L.integralWallBlockZ g W).transpose*L.gram)*ᵥ x) 0 := by rw [hY]
        _ = L.h v x := by
          rw [← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, Matrix.transpose_apply, h, Matrix.toBilin'_apply', dotProduct]
          simp only [← hz]
          rfl
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero s hπ) he.ne_zero)
    rw [mul_assoc,hi,hr,← hq,L.reflectionCoefficient_spec]
  refine ⟨v,hv,funext hz,hq,?_⟩
  apply NaiveOrthogonal.Point.matrix_injective L.gram
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change _*ᵥ x=_*ᵥ x
  refine (congrArg (fun M : Matrix (Fin n) (Fin n) A => M*ᵥ x)
    (L.integralWallBlockPoint_matrix π s hπ g W E Y hE hC hY)).trans ?_
  rw [integralReflectionNaivePoint_apply, L.reflectionLinear_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_one]
  have hc := hcoeff x
  simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_one] at hc
  rw [hc]
  change L.integralWallBlockZ g W i 0*L.reflectionCoefficient π s hπ v hv x=
    L.reflectionCoefficient π s hπ v hv x*v.val i
  rw [← hz]
  exact mul_comm _ _

/-- Every selected unary datum has the same integral reflection, no identification input. -/
theorem WallMinimumData.unary_reflection {g : NaiveOrthogonal.Point L.gram A}
    (B : L.WallMinimumData π g) (hr : B.rank=1) :
    ∃ v : L.normLattice π B.scale, ∃ hv : IsUnit (L.integralQValue π B.scale v),
      B.point L π hπ=L.integralReflectionNaivePoint π B.scale hπ v hv := by
  cases B with
  | mk sc r hsmall W E Y hs hE hC hY hshape =>
    dsimp only at hr
    subst r
    obtain ⟨v,hv,_,_,hp⟩ := L.wallUnary_reflection π sc hπ g W E Y hE hs hC hY
    exact ⟨v,hv,hp⟩
open scoped TensorProduct
variable [IsDiscreteValuationRing A]
variable {T : Type*} [CommRing T] [Algebra A T]

/-- All scalar points are the same retained tensor reflection, with both matrices. -/
theorem integralReflectionNaivePoint_scalar (v : L.normLattice π s)
    (hv : IsUnit (L.integralQValue π s v)) :
    NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) (L.integralReflectionNaivePoint π s hπ v hv)=
      L.reflectionMatrixPoint π s hπ (L.tensorReflectionPointOfIntegral (T := T) π s hπ v hv) := by
  apply NaiveOrthogonal.Point.matrix_injective L.gram
  ext i j
  change algebraMap A T (LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
      (L.integralReflection π s hπ v hv).toLinearEquiv.toLinearMap i j)=
    LinearMap.toMatrix (L.tensorBasis (T := T)) (L.tensorBasis (T := T))
      (L.tensorReflection π s hπ (L.tensorReflectionPointOfIntegral (T := T) π s hπ v hv)).toLinearMap i j
  rw [L.tensorReflection_ofIntegral]
  simp [LinearMap.toMatrix_apply,tensorBasis,Basis.baseChange_apply,Basis.baseChange_repr_tmul,
    LinearEquiv.baseChange,Algebra.smul_def]

end LocalDensityMass.BasedLattice
