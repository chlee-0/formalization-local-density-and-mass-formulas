import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveSymmetricCoordinates

/-! Canonical homogeneous pieces inside the same symmetric algebra.
The pieces are powers of the intrinsic generator range, not chosen by a basis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart
variable {k : Type u} [Field k]
  {V : Type u} [AddCommGroup V] [Module k V]

/-- The canonical degree pieces of Sym(Vdual),independent of any basis. -/
def symmetricDegree (d : ℕ) : Submodule k (SymmetricAlgebra k (Module.Dual k V)) :=
  (LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V)))^d

variable {n : ℕ} (b : Basis (Fin n) k V)

/-- The entire canonical degree-one space maps onto the polynomial degree-one space. -/
theorem dualSymmetricEquiv_degree_one :
    Submodule.map (dualSymmetricEquiv b).toLinearMap
      (LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V))) =
      MvPolynomial.homogeneousSubmodule (Fin n) k 1 := by
  rw [← LinearMap.range_comp]
  have h : (dualSymmetricEquiv b).toLinearMap.comp (SymmetricAlgebra.ι k (Module.Dual k V)) =
      b.dualBasis.constr k MvPolynomial.X := by
    apply b.dualBasis.ext
    intro i
    change dualSymmetricEquiv b (dualSymmetricCoordinate b i) = _
    rw [dualSymmetricEquiv_coordinate]
    simp
  rw [h,Basis.constr_range,MvPolynomial.homogeneousSubmodule_one_eq_span_X]

/-- Exact image of every canonical degree piece, not merely the generators. -/
theorem dualSymmetricEquiv_degree_map (d : ℕ) :
    Submodule.map (dualSymmetricEquiv b).toLinearMap (symmetricDegree (k := k) (V := V) d) =
      MvPolynomial.homogeneousSubmodule (Fin n) k d := by
  change Submodule.map (dualSymmetricEquiv b).toAlgHom.toLinearMap
    ((LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V)))^d) = _
  rw [Submodule.map_pow]
  change (Submodule.map (dualSymmetricEquiv b).toLinearMap
    (LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V))))^d = _
  rw [dualSymmetricEquiv_degree_one,MvPolynomial.homogeneousSubmodule_one_pow]

/-- Whole homogeneous membership is preserved and reflected in the algebra. -/
theorem dualSymmetricEquiv_homogeneous_iff (d : ℕ) (x : SymmetricAlgebra k (Module.Dual k V)) :
    (dualSymmetricEquiv b x).IsHomogeneous d ↔ x ∈ symmetricDegree (k := k) (V := V) d := by
  rw [← MvPolynomial.mem_homogeneousSubmodule,← dualSymmetricEquiv_degree_map b]
  exact ⟨fun h => by
    obtain ⟨y,hy,he⟩ := h
    exact (dualSymmetricEquiv b).injective he ▸ hy,
    fun h => ⟨x,h,rfl⟩⟩

/-- The inverse retains every homogeneous degree. -/
theorem dualSymmetricEquiv_inverse_homogeneous_iff (d : ℕ) (p : MvPolynomial (Fin n) k) :
    (dualSymmetricEquiv b).symm p ∈ symmetricDegree (k := k) (V := V) d ↔ p.IsHomogeneous d := by
  rw [← dualSymmetricEquiv_homogeneous_iff b,(dualSymmetricEquiv b).apply_symm_apply]

/-- Multiplicativity of the intrinsic degree pieces. -/
instance symmetricDegree_gradedMonoid :
    SetLike.GradedMonoid (symmetricDegree (k := k) (V := V)) where
  one_mem := by simp [symmetricDegree]
  mul_mem i j x y hx hy := by
    change x*y ∈ (LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V)))^(i+j)
    rw [pow_add]
    exact Submodule.mul_mem_mul hx hy

include b in
/-- The degree pieces form an internal direct sum. No decomposition certificate. -/
theorem symmetricDegree_isInternal : DirectSum.IsInternal (symmetricDegree (k := k) (V := V)) := by
  letI := MvPolynomial.decomposition (σ := Fin n) (R := k)
  have hp := DirectSum.Decomposition.isInternal (MvPolynomial.homogeneousSubmodule (Fin n) k)
  let e := Submodule.orderIsoMapComap (dualSymmetricEquiv b).toLinearEquiv
  have he : e ∘ symmetricDegree (k := k) (V := V) =
      MvPolynomial.homogeneousSubmodule (Fin n) k := by
    funext d
    exact dualSymmetricEquiv_degree_map b d
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply (iSupIndep_map_orderIso_iff e).mp
    rw [he]
    exact hp.submodule_iSupIndep
  · apply e.injective
    rw [e.map_iSup]
    change (⨆ d,e (symmetricDegree (k := k) (V := V) d)) = e ⊤
    rw [show (fun d => e (symmetricDegree (k := k) (V := V) d)) =
      MvPolynomial.homogeneousSubmodule (Fin n) k from he]
    rw [hp.submodule_iSup_eq_top,e.map_top]

/-- GradedAlgebra on the same symmetric algebra with intrinsic degree pieces. -/
@[instance_reducible]
def symmetricGradedAlgebra : GradedAlgebra (symmetricDegree (k := k) (V := V)) :=
  (symmetricDegree_isInternal b).gradedAlgebra

/-- Homogeneous symmetric numerators have the exact old quotient-chart value. -/
theorem symmetric_homogeneous_evaluate {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i))
    (x : SymmetricAlgebra k (Module.Dual k V)) {d : ℕ}
    (hx : x ∈ symmetricDegree (k := k) (V := V) d) :
    evaluate v i hi (Ideal.Quotient.mkₐ k (chartIdeal i) (dualSymmetricEquiv b x)) =
      symmetricCoordinateEvaluation b v x * (inverse (v i) hi)^d := by
  rw [evaluate_homogeneous v i hi _ ((dualSymmetricEquiv_homogeneous_iff b d x).mpr hx)]
  have h := congrArg (fun f : SymmetricAlgebra k (Module.Dual k V) →ₐ[k] R => f x)
    (symmetricCoordinateEvaluation_triangle b v)
  exact congrArg (fun a => a*(inverse (v i) hi)^d) h

/-- Clearing the honest unit denominator retains the entire intrinsic symmetric numerator. -/
theorem symmetric_homogeneous_evaluate_clear {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i))
    (x : SymmetricAlgebra k (Module.Dual k V)) {d : ℕ}
    (hx : x ∈ symmetricDegree (k := k) (V := V) d) :
    (v i)^d * evaluate v i hi
      (Ideal.Quotient.mkₐ k (chartIdeal i) (dualSymmetricEquiv b x)) =
        symmetricCoordinateEvaluation b v x := by
  rw [symmetric_homogeneous_evaluate b v i hi x hx,mul_left_comm,← mul_pow,mul_inverse,one_pow,mul_one]

end LocalDensityMass.RepresentationProjectiveCharts
