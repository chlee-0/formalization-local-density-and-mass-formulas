import LocalDensityMass.Geometry.Smoothening.DeltaLieSmithLength
import LocalDensityMass.LocalDensity.Basic.CountingSupport
import Mathlib.GroupTheory.Index

/-! The cardinality of the cokernel of an integral derivative over a DVR. -/

open scoped BigOperators ENat

namespace LocalDensity

open LocalDensityMass.Hanke

variable {R M N ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι]

/-- The index of the image of an injective square lattice map is the residue
cardinality raised to the valuation of its determinant in the given bases. -/
theorem card_quotient_range_eq_q_pow_det
    (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Nat.card (N ⧸ LinearMap.range f) =
      DVR.q R ^ (IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN f).det).toNat := by
  classical
  letI := Module.Free.of_basis bM
  letI := Module.Finite.of_basis bM
  letI := Module.Free.of_basis bN
  letI := Module.Finite.of_basis bN
  let S := LinearMap.range f
  have hr : Module.finrank R S = Module.finrank R N := by
    calc
      Module.finrank R S = Module.finrank R M := LinearMap.finrank_range_of_inj hf
      _ = Fintype.card ι := Module.finrank_eq_card_basis bM
      _ = Module.finrank R N := (Module.finrank_eq_card_basis bN).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let a := S.smithNormalFormCoeffs bN hr
  choose k u hu using
    fun i : ι => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (S.smithNormalFormCoeffs_ne_zero bN hr i) hπ
  have hid (i : ι) : Ideal.span ({a i} : Set R) = Ideal.span {π ^ k i} := by
    change Ideal.span ({S.smithNormalFormCoeffs bN hr i} : Set R) = _
    rw [hu i, Ideal.span_singleton_mul_left_unit (u i).isUnit]
  let e := S.quotientEquivPiSpan bN hr
  have hpow : Module.length R (N ⧸ S) = (↑(∑ i, k i) : ℕ∞) := by
    rw [e.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Module.length R (R ⧸ Ideal.span ({a i} : Set R)) = _
    rw [hid i, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  have hdet := (LocalDensityMass.VolumeMatrices.smith_length_det bM bN f hf).1
  have hv : (IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN f).det).toNat =
      ∑ i, k i := by
    rw [← hdet, hpow, ENat.toNat_natCast]
  rw [hv, Nat.card_congr e.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change Nat.card (R ⧸ Ideal.span ({a i} : Set R)) = _
  rw [hid i, DVR.card_quot_pow π hπ]

/-- The finite relative index in the ambient additive groups is computed from
the determinant of the same map on their source and target lattice bases. -/
theorem relIndex_map_eq_q_pow_det
    {E F : Type*} [AddCommGroup E] [AddCommGroup F] (e : E ≃+ F)
    (P : AddSubgroup E) (Q : AddSubgroup F) [Module R P] [Module R Q]
    (bP : Module.Basis ι R P) (bQ : Module.Basis ι R Q)
    (f : P →ₗ[R] Q) (h : ∀ x : P, (f x : F) = e (x : E)) :
    (P.map e.toAddMonoidHom).relIndex Q =
      DVR.q R ^ (IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bP bQ f).det).toNat := by
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    rw [← h x, ← h y, hxy]
  have himage : (P.map e.toAddMonoidHom).addSubgroupOf Q =
      (LinearMap.range f).toAddSubgroup := by
    ext y
    change (y : F) ∈ P.map e.toAddMonoidHom ↔ y ∈ LinearMap.range f
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      rw [h]
      exact hxy
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, (h x).symm⟩
  rw [AddSubgroup.relIndex, himage]
  exact card_quotient_range_eq_q_pow_det bP bQ f hf

end LocalDensity
