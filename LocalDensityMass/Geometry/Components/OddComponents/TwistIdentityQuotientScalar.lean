import Mathlib.RingTheory.TensorProduct.Quotient

/-! The whole tensor extension of the residue identity quotient. -/

noncomputable section
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

variable {k R B : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k R] [Algebra k B]
variable (e : R)

private theorem identityComplement_map :
    (Ideal.span ({1 - e} : Set R)).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R).toRingHom =
      Ideal.span ({1 - (1 : B) ⊗ₜ[k] e} : Set (B ⊗[k] R)) := by
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {(Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R) (1 - e)} = _
  rw [map_sub, map_one, Algebra.TensorProduct.includeRight_apply]

/-- The quotient extends to the ideal of the tensor
identity complement. -/
def identityComplementTensorEquiv :
    B ⊗[k] (R ⧸ Ideal.span {1 - e}) ≃ₐ[k]
      (B ⊗[k] R) ⧸ Ideal.span {1 - (1 : B) ⊗ₜ[k] e} :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := k) k R B (Ideal.span {1 - e})).trans
    (Ideal.quotientEquivAlgOfEq k (identityComplement_map e))

/-- Compare the whole quotient arrow, with the quadratic residue algebra
in the left factor at the specialization. -/
theorem identityComplementTensorEquiv_comp :
    (identityComplementTensorEquiv (k := k) (B := B) e).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e}))) =
    Ideal.Quotient.mkₐ k (Ideal.span {1 - (1 : B) ⊗ₜ[k] e}) := by
  apply Algebra.TensorProduct.ext'
  intro b r
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change identityComplementTensorEquiv (k := k) (B := B) e
    (b ⊗ₜ[k] Ideal.Quotient.mk (Ideal.span {1 - e}) r) = _
  simp only [identityComplementTensorEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.Quotient.mkₐ_eq_mk]
  rfl

theorem identityComplementTensorMap_surjective :
    Function.Surjective
      (Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e}))) := by
  intro x
  let v := identityComplementTensorEquiv (k := k) (B := B) e
  obtain ⟨y, hy⟩ := (Ideal.Quotient.mkₐ_surjective k _ : Function.Surjective
    (Ideal.Quotient.mkₐ k (Ideal.span ({1 - (1 : B) ⊗ₜ[k] e} : Set (B ⊗[k] R))))) (v x)
  refine ⟨y, v.injective ?_⟩
  exact (AlgHom.congr_fun (identityComplementTensorEquiv_comp (k := k) (B := B) e) y).trans hy

theorem identityComplementTensorMap_ker :
    RingHom.ker
      (Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e}))).toRingHom =
    Ideal.span {1 - (1 : B) ⊗ₜ[k] e} := by
  ext x
  let v := identityComplementTensorEquiv (k := k) (B := B) e
  let q := Algebra.TensorProduct.map (AlgHom.id k B) (Ideal.Quotient.mkₐ k (Ideal.span {1 - e}))
  change q x = 0 ↔ x ∈ _
  have hx := AlgHom.congr_fun (identityComplementTensorEquiv_comp (k := k) (B := B) e) x
  change v (q x) = Ideal.Quotient.mkₐ k _ x at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q x = 0 ↔ Ideal.Quotient.mkₐ k _ x = 0
  rw [← hx, map_eq_zero_iff v v.injective]

end LocalDensityMass.BasedLattice
