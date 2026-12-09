import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FullResidualReflections

/-! Symmetry scalar change retains the whole quadratic form, both
full inverse matrices and the same nilradical quotient coordinates. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M K E : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  [Module.Free A M] [Field K] [Algebra A K] [Field E] [Algebra A E]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- Raw polar values, not an associated form divided by two, commute with scalars. -/
theorem symmetry_polar_natural (φ : K →ₐ[A] E) (x v : K ⊗[A] M) :
    QuadraticMap.polar (ScalarExtension.quadratic (T := E) Q)
      (ScalarExtension.map φ x) (ScalarExtension.map φ v) =
        φ (QuadraticMap.polar (ScalarExtension.quadratic (T := K) Q) x v) := by
  simp only [QuadraticMap.polar, ← map_add, ScalarExtension.quadratic_natural, map_sub]

/-- Nonzero norm is retained by the receiving field embedding. -/
theorem symmetry_norm_natural (φ : K →ₐ[A] E) (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    ScalarExtension.quadratic (T := E) Q (ScalarExtension.map φ v) ≠ 0 := by
  rw [ScalarExtension.quadratic_natural]
  intro h
  apply hv
  exact φ.toRingHom.injective (h.trans (map_zero φ.toRingHom).symm)

/-- Full matrix point action on each basis tensor. -/
theorem pointMap_action_tmul (φ : K →ₐ[A] E) (g : pointGroup b Q K) (x : M) :
    NaiveOrthogonal.linearEquiv 0 (b.baseChange E) (pointMap b Q φ g).val (1 ⊗ₜ[A] x) =
      ScalarExtension.map φ (NaiveOrthogonal.linearEquiv 0 (b.baseChange K) g.val (1 ⊗ₜ[A] x)) :=
  (action_natural_tmul b φ g.val.matrix x).symm

/-- Full point equality is detected by the finite receiving basis. -/
theorem point_ext_basis (p q : pointGroup b Q E)
    (h : ∀ j, NaiveOrthogonal.linearEquiv 0 (b.baseChange E) p.val (1 ⊗ₜ[A] b j) =
      NaiveOrthogonal.linearEquiv 0 (b.baseChange E) q.val (1 ⊗ₜ[A] b j)) : p = q := by
  have he : (NaiveOrthogonal.linearEquiv 0 (b.baseChange E) p.val).toLinearMap =
      (NaiveOrthogonal.linearEquiv 0 (b.baseChange E) q.val).toLinearMap := by
    apply (b.baseChange E).ext (σ := RingHom.id E)
      (f₁ := (NaiveOrthogonal.linearEquiv 0 (b.baseChange E) p.val).toLinearMap)
      (f₂ := (NaiveOrthogonal.linearEquiv 0 (b.baseChange E) q.val).toLinearMap)
    intro j
    simp only [Basis.baseChange_apply]
    exact h j
  apply point_ext_action
  intro x
  exact LinearMap.congr_fun he x

/-- Every full quadratic point keeps its entire coordinate map under scalars. -/
theorem pointCoordinates_natural (φ : K →ₐ[A] E) (g : pointGroup b Q K) :
    φ.comp ((represented b Q).symm g) = (represented b Q).symm (pointMap b Q φ g) := by
  apply (represented b Q).injective
  rw [represented_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Whole nilradical quotient coordinates commute with every receiving field map. -/
theorem pointReducedCoordinates_natural (φ : K →ₐ[A] E) (g : pointGroup b Q K) :
    φ.comp (ReducedCoordinates.factor ((represented b Q).symm g)) =
      ReducedCoordinates.factor ((represented b Q).symm (pointMap b Q φ g)) := by
  rw [ReducedCoordinates.factor_natural, pointCoordinates_natural]

/-- Scalar change retains the literal full identity through the nilradical quotient. -/
theorem identityReducedCoordinates_natural (φ : K →ₐ[A] E) :
    φ.comp (ReducedCoordinates.factor ((represented b Q).symm (1 : pointGroup b Q K))) =
      ReducedCoordinates.factor ((represented b Q).symm (1 : pointGroup b Q E)) := by
  exact (pointReducedCoordinates_natural b Q φ 1).trans
    (congrArg (fun g : pointGroup b Q E => ReducedCoordinates.factor ((represented b Q).symm g))
      (pointMap b Q φ).map_one)

variable [CharP K 2] [CharP E 2]
/-- Every tensor vector retains the eq5a action across fields. -/
theorem symmetry_action_natural (φ : K →ₐ[A] E) (v x : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    ScalarExtension.map φ
      (Quadratic.symmetryIsometry (ScalarExtension.quadratic (T := K) Q) v hv x) =
        Quadratic.symmetryIsometry (ScalarExtension.quadratic (T := E) Q)
          (ScalarExtension.map φ v) (symmetry_norm_natural Q φ v hv) (ScalarExtension.map φ x) := by
  simp only [Quadratic.symmetryIsometry_apply, map_add, ScalarExtension.map_smul,
    symmetry_polar_natural Q, ScalarExtension.quadratic_natural, map_div₀]

/-- Both full point arrays change by the scalar map, with no lifting certificate. -/
theorem symmetryPoint_natural (φ : K →ₐ[A] E) (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    pointMap b Q φ (symmetryPoint b Q v hv) =
      symmetryPoint b Q (ScalarExtension.map φ v) (symmetry_norm_natural Q φ v hv) := by
  apply point_ext_basis
  intro j
  rw [pointMap_action_tmul]
  have h := symmetry_action_natural Q φ v (1 ⊗ₜ[A] b j) hv
  simpa only [symmetryPoint_action, Quadratic.symmetryIsometry_apply,
    ScalarExtension.map_tmul, map_one] using h

/-- Entire full coordinate algebra maps commute with symmetry scalar change. -/
theorem symmetryCoordinates_natural (φ : K →ₐ[A] E) (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    φ.comp ((represented b Q).symm (symmetryPoint b Q v hv)) =
      (represented b Q).symm (symmetryPoint b Q (ScalarExtension.map φ v)
        (symmetry_norm_natural Q φ v hv)) := by
  apply (represented b Q).injective
  rw [represented_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, symmetryPoint_natural]

/-- Reduced coordinates keep every coefficient under the same scalar map. -/
theorem reducedSymmetryCoordinates_natural (φ : K →ₐ[A] E) (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    φ.comp (reducedSymmetryCoordinates b Q v hv) =
      reducedSymmetryCoordinates b Q (ScalarExtension.map φ v) (symmetry_norm_natural Q φ v hv) := by
  rw [reducedSymmetryCoordinates, ReducedCoordinates.factor_natural, symmetryCoordinates_natural]
  rfl
end LocalDensityMass.QuadraticOrthogonal
