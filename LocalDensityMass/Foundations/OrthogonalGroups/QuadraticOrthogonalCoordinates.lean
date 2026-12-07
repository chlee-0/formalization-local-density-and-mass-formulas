import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions

/-! Literal quadratic-isometry coordinates over every algebra, including
characteristic two and zero algebras. Both inverse matrices are retained. -/
noncomputable section
open Matrix Module TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
    {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)
variable {T U : Type u} [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]

omit [Module.Free A M] in
/-- Scalar change follows the literal basis matrix action on every old vector. -/
theorem action_natural_tmul (φ : T →ₐ[A] U) (G : Matrix (Fin r) (Fin r) T) (x : M) :
    ScalarExtension.map φ (Matrix.toLin (b.baseChange T) (b.baseChange T) G (1 ⊗ₜ[A] x)) =
      Matrix.toLin (b.baseChange U) (b.baseChange U) (G.map φ) (1 ⊗ₜ[A] x) := by
  simp only [Matrix.toLin_apply, Basis.baseChange_repr_tmul, Basis.baseChange_apply,
    Matrix.mulVec, dotProduct, Algebra.smul_def, mul_one, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ScalarExtension.map_smul]
  simp only [ScalarExtension.map_tmul, map_one, map_sum, map_mul, φ.commutes, Matrix.map_apply]

/-- The literal full quadratic subgroup of the two-inverse-matrix linear group. -/
def pointGroup (T : Type u) [CommRing T] [Algebra A T] :
    Subgroup (NaiveOrthogonal.Point (0 : Matrix (Fin r) (Fin r) A) T) where
  carrier := {g | ∀ w : T ⊗[A] M,
    ScalarExtension.quadratic (T := T) Q
      (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g w) =
      ScalarExtension.quadratic (T := T) Q w}
  one_mem' w := by
    change ScalarExtension.quadratic Q (Matrix.toLin _ _ 1 w) = _
    rw [Matrix.toLin_one]; rfl
  mul_mem' {g h} hg hh w := by
    rw [NaiveOrthogonal.linearEquiv_mul 0 (b.baseChange T)]
    change ScalarExtension.quadratic Q
      (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g
        (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) h w)) = _
    rw [hg, hh]
  inv_mem' {g} hg w := by
    have h := hg ((NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g).symm w)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- Changing coefficients retains both inverse matrices and the entire quadratic form. -/
def pointMap (φ : T →ₐ[A] U) : pointGroup b Q T →* pointGroup b Q U where
  toFun g := ⟨g.val.map 0 φ, by
    have h : (ScalarExtension.quadratic (T := U) Q).comp
        (Matrix.toLin (b.baseChange U) (b.baseChange U) (g.val.matrix.map φ)) =
          ScalarExtension.quadratic (T := U) Q := by
      apply baseChange_ext
      intro x
      change ScalarExtension.quadratic (T := U) Q
        (Matrix.toLin (b.baseChange U) (b.baseChange U) (g.val.matrix.map φ) (1 ⊗ₜ[A] x)) = _
      rw [← action_natural_tmul, ScalarExtension.quadratic_natural]
      change φ (ScalarExtension.quadratic Q (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val
        (1 ⊗ₜ[A] x))) = _
      rw [g.property]
      simp only [ScalarExtension.quadratic_tmul, mul_one, φ.commutes]
    intro w
    exact congrArg (fun q => q w) h⟩
  map_one' := by
    apply Subtype.ext
    exact (NaiveOrthogonal.Point.mapHom 0 φ).map_one
  map_mul' g h := by
    apply Subtype.ext
    exact (NaiveOrthogonal.Point.mapHom 0 φ).map_mul g.val h.val

/-- Inverse-matrix quadratic points are the true quadratic orthogonal group. -/
def pointsOrthogonalEquiv (T : Type u) [CommRing T] [Algebra A T] :
    pointGroup b Q T ≃* Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := T) Q) where
  toFun g := ⟨NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val, g.property⟩
  invFun g := ⟨NaiveOrthogonal.ofIsometry (0 : Matrix (Fin r) (Fin r) A) (b.baseChange T)
    (0 : LinearMap.BilinForm T (T ⊗[A] M)) (by ext j k; simp) g.val (by simp), by
    intro w
    change ScalarExtension.quadratic Q (Matrix.toLin _ _ (LinearMap.toMatrix _ _ g.val.toLinearMap) w) = _
    rw [Matrix.toLin_toMatrix]
    exact g.property w⟩
  left_inv g := by
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> exact LinearMap.toMatrix_toLin _ _ _
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact Matrix.toLin_toMatrix _ _ g.val.toLinearMap
  map_mul' g h := by
    apply Subtype.ext
    exact NaiveOrthogonal.linearEquiv_mul 0 (b.baseChange T) g.val h.val
end LocalDensityMass.QuadraticOrthogonal
