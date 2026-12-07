import LocalDensityMass.Foundations.FlatDescent.ResidueTensorUniversal

/-! Residue tensor equivalence, explicit scalar API and both whole comparisons. -/
noncomputable section
open TensorProduct
universe u
namespace LocalDensityMass.ScalarResidualQuotient
variable (A k S M : Type u) [CommRing A] [CommRing k] [CommRing S]
    [Algebra A k] [Algebra A S] [Algebra k S] [IsScalarTower A k S]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower A k M]

/-- Residue-ring tensor change is linear in all receiving coefficients. -/
def residueTensorEquiv (h : Function.Surjective (algebraMap A k)) :
    S ⊗[k] M ≃ₗ[S] S ⊗[A] M := by
  letI : CompatibleSMul A k S M := residueCompatible A k S M h
  let e : S ⊗[k] M ≃ₗ[S] S ⊗[A] M :=
    TensorProduct.equivOfCompatibleSMul A k S S M
  let f : S ⊗[k] M →ₗ[S] S ⊗[A] M :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := by
        intro a w
        induction w using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero, RingHom.id_apply]
        | tmul b x => rfl
        | add w z hw hz => simpa only [smul_add, map_add, RingHom.id_apply] using congrArg₂ (· + ·) hw hz }
  exact LinearEquiv.ofBijective f e.bijective

@[simp] theorem residueTensorEquiv_tmul (h : Function.Surjective (algebraMap A k)) (s : S) (x : M) :
    residueTensorEquiv A k S M h (s ⊗ₜ[k] x) = s ⊗ₜ[A] x := rfl

@[simp] theorem residueTensorEquiv_symm_tmul (h : Function.Surjective (algebraMap A k)) (s : S) (x : M) :
    (residueTensorEquiv A k S M h).symm (s ⊗ₜ[A] x) = s ⊗ₜ[k] x :=
  (residueTensorEquiv A k S M h).symm_apply_eq.mpr rfl

/-- The entire receiving comparison equals the balanced comparison. -/
theorem residueTensorEquiv_eq_comparison (h : Function.Surjective (algebraMap A k)) :
    residueTensorEquiv A k S M h = ResidueTensorUniversal.comparison A k S M h := by
  apply LinearEquiv.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul s x => rfl

/-- The whole inverse is the reverse comparison on every vector. -/
theorem residueTensorEquiv_symm_eq_comparison (h : Function.Surjective (algebraMap A k)) :
    (residueTensorEquiv A k S M h).symm = (ResidueTensorUniversal.comparison A k S M h).symm := by
  rw [residueTensorEquiv_eq_comparison A k S M h]

end LocalDensityMass.ScalarResidualQuotient
