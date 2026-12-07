import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalSmooth
import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizerGroup

/-! Exact invertible matrix lifts fixing the vector. The remaining
quadratic defect stays explicit. This does not assert a quadratic isometry lift. -/
noncomputable section
open Matrix Module
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section MatrixCorrection
variable {B C : Type u} [CommRing B] [CommRing C] {r : ℕ}

/-- Subtract the rank-one fixed-vector defect, using a functional. -/
def fixedVectorCorrection (P : Matrix (Fin r) (Fin r) B) (v w : Fin r → B) :=
  P - Matrix.vecMulVec (P *ᵥ v - v) w

/-- A normalized functional makes the vector fixed exactly. -/
theorem fixedVectorCorrection_fix (P : Matrix (Fin r) (Fin r) B) (v w : Fin r → B)
    (hw : w ⬝ᵥ v = 1) : fixedVectorCorrection P v w *ᵥ v = v := by
  rw [fixedVectorCorrection, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hw]
  simp

/-- The entire matrix reduction is unchanged when its reduction fixes v. -/
theorem fixedVectorCorrection_reduction (q : B →+* C)
    (P : Matrix (Fin r) (Fin r) B) (v w : Fin r → B)
    (hg : P.map q *ᵥ (q ∘ v) = q ∘ v) :
    (fixedVectorCorrection P v w).map q = P.map q := by
  apply Matrix.ext
  intro i j
  have hd : q ((P *ᵥ v) i) = q (v i) := by
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      Function.comp_apply] using congrFun hg i
  change q (P i j - ((P *ᵥ v) i-v i)*w j) = q (P i j)
  rw [map_sub, map_mul, map_sub, hd, sub_self, zero_mul, sub_zero]
end MatrixCorrection

section QuadraticDefect
variable {B W : Type u} [CommRing B] [AddCommGroup W] [Module B W]

/-- A linear lift fixing a polar-radical vector has zero defect there,
and its entire quadratic defect retains that vector in its polar kernel. -/
theorem fixed_linear_quadratic_defect (Q : QuadraticForm B W) (r₀ : W)
    (P : W →ₗ[B] W) (hfix : P r₀ = r₀) (hr : r₀ ∈ LinearMap.ker Q.polarBilin) :
    (Q.comp P-Q) r₀ = 0 ∧
      ∀ x, (Q.comp P-Q).polarBilin r₀ x = 0 := by
  have hz (x : W) : QuadraticMap.polar (Q : W → B) r₀ x = 0 := LinearMap.congr_fun hr x
  constructor
  · change Q (P r₀)-Q r₀ = 0
    rw [hfix,sub_self]
  · intro x
    change (Q (P (r₀+x))-Q (r₀+x)) -
      (Q (P r₀)-Q r₀) - (Q (P x)-Q x) = 0
    rw [map_add,hfix,QuadraticMap.map_add Q,QuadraticMap.map_add Q,hz,hz]
    ring
end QuadraticDefect

variable {k V B : Type u} [Field k] [AddCommGroup V] [Module k V]
  [Module.Free k V] [CommRing B] [Algebra k B]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- A nonzero vector has a nonzero coordinate. -/
theorem exists_nonzero_coordinate (hr : r₀ ≠ 0) :
    ∃ j : Fin r, b.repr r₀ j ≠ 0 := by
  by_contra h
  apply hr
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  simpa only [map_zero, Finsupp.zero_apply] using not_exists_not.mp h j

/-- Normalization divides only in the base field. Every receiving algebra,
including the zero ring, retains the exact scalar identity. -/
theorem coordinate_functional (j : Fin r) (hj : b.repr r₀ j ≠ 0) :
    (fun l => if l=j then algebraMap k B ((b.repr r₀ j)⁻¹) else 0) ⬝ᵥ
      (fun l => algebraMap k B (b.repr r₀ l)) = 1 := by
  classical
  simp only [dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← map_mul, inv_mul_cancel₀ hj, map_one]

/-- The polar form restricts nondegenerately to the kernel of
any normalized functional. No receiving complement form is supplied. -/
theorem polar_complement_nondegenerate
    (ℓ : V →ₗ[k] k) (hℓ : ℓ r₀ = 1)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    (LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.ker ℓ)).Nondegenerate := by
  have hr : r₀ ∈ LinearMap.ker Q.polarBilin := by
    rw [hker]
    exact Submodule.subset_span (Set.mem_singleton r₀)
  have hright (x : V) : Q.polarBilin x r₀ = 0 :=
    (QuadraticMap.polar_comm Q x r₀).trans (LinearMap.congr_fun hr x)
  have hrefl : (LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.ker ℓ)).IsRefl :=
    fun x y h => (QuadraticMap.polar_comm Q y.val x.val).trans h
  apply hrefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have hxker : x.val ∈ LinearMap.ker Q.polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have hy : y - ℓ y • r₀ ∈ LinearMap.ker ℓ := by
      simp only [LinearMap.mem_ker, map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]
    have h := hx ⟨y-ℓ y • r₀,hy⟩
    change Q.polarBilin x.val (y-ℓ y • r₀) = 0 at h
    simpa only [map_sub, map_smul, hright, smul_zero, sub_zero, LinearMap.zero_apply] using h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hker ▸ hxker)
  have ha0 : a = 0 := by
    have h := congrArg ℓ ha
    have hx0 : ℓ x.val = 0 := x.property
    simpa only [map_smul, hℓ, smul_eq_mul, mul_one, hx0] using h
  apply Subtype.ext
  change x.val = 0
  rw [← ha,ha0,zero_smul]

include b in
/-- The finite basis constructs its normalized functional and
nondegenerate restricted polar form. The anisotropic vector need not have Q=1. -/
theorem exists_polar_complement (hQr : Q r₀ ≠ 0)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    ∃ ℓ : V →ₗ[k] k, ℓ r₀ = 1 ∧
      (LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.ker ℓ)).Nondegenerate := by
  have hr : r₀ ≠ 0 := by
    intro h
    apply hQr
    rw [h,map_zero]
  obtain ⟨j,hj⟩ := exists_nonzero_coordinate b r₀ hr
  let ℓ := (b.repr r₀ j)⁻¹ • b.coord j
  have hℓ : ℓ r₀ = 1 := by
    change (b.repr r₀ j)⁻¹ * (b.repr r₀ j) = 1
    exact inv_mul_cancel₀ hj
  exact ⟨ℓ,hℓ,polar_complement_nondegenerate Q r₀ ℓ hℓ hker⟩

/-- Lift the same fixed-vector quadratic point to an invertible matrix
fixing the same vector exactly. Both inverse matrices reduce correctly. The
all-vector quadratic defect is retained as ideal-valued, not silently solved. -/
theorem exists_fixed_linear_lift_squareZero [CharP k 2]
    (hr : r₀ ≠ 0) (I : Ideal B) (hI : I^2=⊥)
    (g : fixedPointGroup b Q r₀ (B ⧸ I)) :
    ∃ y : NaiveOrthogonal.Point (0 : Matrix (Fin r) (Fin r) k) B,
      y.matrix.map (Ideal.Quotient.mkₐ k I) = g.val.val.matrix ∧
      y.inverse.map (Ideal.Quotient.mkₐ k I) = g.val.val.inverse ∧
      NaiveOrthogonal.linearEquiv 0 (b.baseChange B) y (1 ⊗ₜ[k] r₀) =
        1 ⊗ₜ[k] r₀ ∧
      (∀ x : B ⊗[k] V, ((ScalarExtension.quadratic (T := B) Q).comp
        (Matrix.toLin (b.baseChange B) (b.baseChange B) y.matrix) -
          ScalarExtension.quadratic (T := B) Q) x ∈ I) := by
  classical
  obtain ⟨j,hj⟩ := exists_nonzero_coordinate b r₀ hr
  let q := Ideal.Quotient.mkₐ k I
  let P : Matrix (Fin r) (Fin r) B := fun i l =>
    (Ideal.Quotient.mk_surjective (g.val.val.matrix i l)).choose
  have hP : P.map q = g.val.val.matrix := by
    apply Matrix.ext
    intro i l
    exact (Ideal.Quotient.mk_surjective (g.val.val.matrix i l)).choose_spec
  let v : Fin r → B := fun l => algebraMap k B (b.repr r₀ l)
  let w : Fin r → B := fun l => if l=j then algebraMap k B ((b.repr r₀ j)⁻¹) else 0
  have hw : w ⬝ᵥ v = 1 := coordinate_functional (B := B) b r₀ j hj
  have hg : P.map q.toRingHom *ᵥ (q.toRingHom ∘ v) = q.toRingHom ∘ v := by
    have h := congrArg (fun x => ((b.baseChange (B ⧸ I)).repr x : Fin r → B ⧸ I)) g.property
    change ((b.baseChange (B ⧸ I)).repr
      (Matrix.toLin (b.baseChange (B ⧸ I)) (b.baseChange (B ⧸ I))
        g.val.val.matrix (1 ⊗ₜ[k] r₀)) : Fin r → B ⧸ I) = _ at h
    rw [Matrix.repr_toLin] at h
    have hv : (fun l => q (v l)) =
        (fun l => (b.baseChange (B ⧸ I)).repr (1 ⊗ₜ[k] r₀) l) := by
      funext l
      simp only [v, AlgHom.commutes, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    change P.map q *ᵥ (fun l => q (v l)) = (fun l => q (v l))
    rw [hP,hv]
    exact h
  let Z := fixedVectorCorrection P v w
  have hZ : Z.map q = g.val.val.matrix :=
    (fixedVectorCorrection_reduction q.toRingHom P v w hg).trans hP
  have hu : IsUnit Z := NaiveOrthogonal.matrix_isUnit_of_quotient I ⟨2,hI⟩ Z (by
    change IsUnit (Z.map q)
    rw [hZ]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse g.val.val.mul_inverse))
  let y : NaiveOrthogonal.Point (0 : Matrix (Fin r) (Fin r) k) B :=
    { matrix := Z
      inverse := Z⁻¹
      mul_inverse := Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      inverse_mul := Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      gram_eq := by simp }
  refine ⟨y,hZ,?_,?_,?_⟩
  · have hyi := congrArg (fun M => M.map q) y.mul_inverse
    have hq1 : (1 : Matrix (Fin r) (Fin r) B).map q = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [Matrix.map_mul,hq1] at hyi
    change Z.map q * y.inverse.map q = 1 at hyi
    rw [hZ] at hyi
    rw [← Matrix.one_mul (y.inverse.map q), ← g.val.val.inverse_mul,
      Matrix.mul_assoc, hyi, Matrix.mul_one]
  · apply (b.baseChange B).repr.injective
    change (b.baseChange B).repr (Matrix.toLin (b.baseChange B) (b.baseChange B)
      Z (1 ⊗ₜ[k] r₀)) = _
    apply Finsupp.ext
    intro l
    rw [Matrix.repr_toLin]
    have hv : (fun l => (b.baseChange B).repr (1 ⊗ₜ[k] r₀) l) = v := by
      funext l
      simp only [v, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    change (Z *ᵥ (fun l => (b.baseChange B).repr (1 ⊗ₜ[k] r₀) l)) l = _
    rw [hv, fixedVectorCorrection_fix P v w hw]
    exact (congrFun hv l).symm
  · intro x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (ScalarExtension.quadratic Q
      (Matrix.toLin (b.baseChange B) (b.baseChange B) Z x) -
        ScalarExtension.quadratic Q x) = 0
    rw [map_sub, ← ScalarExtension.quadratic_natural q Q,
      ← ScalarExtension.quadratic_natural q Q, action_natural b q Z, hZ]
    exact sub_eq_zero.mpr (g.val.property (ScalarExtension.map q x))
end LocalDensityMass.QuadraticOrthogonal
