import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction
import TauCeti.Algebra.Coalgebra.Comodule.Flag.Induction

/-! # representations of a Spec group as TauCeti comodules

For ANY field `K`, ANY commutative Hopf algebra `H` over `K` with the Spec group comparison group
`specGroup H` on `affine H`, and every finite rational representation
`r : SchemeLinear.Representation (affine H) b`:
* `nativeComodule H b r : TauCeti.Comodule K H V`: the comodule whose coaction is the existing
 whole coaction `SchemeLinear.nativeCoaction H b r`; its laws are the existing
 `nativeCoaction_coassoc`/`nativeCoaction_counit`, read through `comultiplication_specGroup`/`counit_specGroup`;
* `nativeComodule_coact_eq_iff`: the TauCeti fixed-vector equation is EXACTLY the whole
 coaction invariance (existing `invariant_iff`);
* `isUnipotent_affine_of_hasNonzeroFixedVector`: if every such comodule on a nonzero finite space
 has a TauCeti nonzero fixed vector, then `affine H` is natively unipotent
 (`SchemeLinear.IsUnipotent`, the universal rational-representation definition).

Whole coaction; nilpotents kept. No characteristic restriction. No caller compatibility premise.
The fixed-vector hypothesis follows from TauCeti's `Comodule.hasNonzeroFixedVector_of_forall_isUnipotentPoint` for unipotent groups.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {K : Type u} [Field K] (H : Type u) [CommRing H] [HopfAlgebra K H]

attribute [local instance] specGroup

/-- `affine H` has affine underlying scheme. -/
local instance comoduleAffineCentre :
    IsAffine (LocalDensityMass.AffineEtaleReduction.affine (A := K) H).left :=
  inferInstanceAs (IsAffine (Spec _))

variable {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V)
  (r : LocalDensityMass.SchemeLinear.Representation
    (LocalDensityMass.AffineEtaleReduction.affine (A := K) H) b)

/-- The whole coaction of a representation of the Spec group of `H` is a
TauCeti right comodule over `H`. -/
def nativeComodule : TauCeti.Comodule K H V where
  coact := LocalDensityMass.SchemeLinear.nativeCoaction H b r
  coassoc := by
    apply LinearMap.ext
    intro v
    have h := LocalDensityMass.SchemeLinear.nativeCoaction_coassoc H b r v
    rw [comultiplication_specGroup, Bialgebra.toLinearMap_comulAlgHom] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_def,
      LinearMap.lTensor_def]
    rw [h, LinearEquiv.apply_symm_apply]
  lTensor_counit_comp_coact := by
    apply LinearMap.ext
    intro v
    have h := LocalDensityMass.SchemeLinear.nativeCoaction_counit H b r v
    rw [counit_specGroup, Bialgebra.toLinearMap_counitAlgHom] at h
    simp only [LinearMap.comp_apply, LinearMap.lTensor_def, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    apply (TensorProduct.rid K V).injective
    rw [TensorProduct.rid_tmul, one_smul]
    exact h

/-- The TauCeti fixed-vector equation for `nativeComodule` is exactly the whole coaction invariance of the representation. -/
theorem nativeComodule_coact_eq_iff (v : V) :
    (letI := nativeComodule H b r
     TauCeti.Comodule.coact (R := K) (C := H) (M := V) v = v ⊗ₜ[K] (1 : H)) ↔
      LocalDensityMass.SchemeLinear.coaction (LocalDensityMass.AffineEtaleReduction.affine (A := K) H)
          b r v =
        v ⊗ₜ[K] (1 : LocalDensityMass.SchemeLinear.coordinateRing
          (LocalDensityMass.AffineEtaleReduction.affine (A := K) H)) :=
  LocalDensityMass.SchemeLinear.invariant_iff H b r v

/-- If every finite rational representation of the Spec group of `H` on a
nonzero space gives a TauCeti comodule with a nonzero fixed vector, then `affine H` is natively
unipotent. -/
theorem isUnipotent_affine_of_hasNonzeroFixedVector
    (h : ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
      (N : ℕ) (c : Module.Basis (Fin N) K W)
      (s : LocalDensityMass.SchemeLinear.Representation
        (LocalDensityMass.AffineEtaleReduction.affine (A := K) H) c),
      letI := nativeComodule H c s
      TauCeti.Comodule.HasNonzeroFixedVector K H W) :
    LocalDensityMass.SchemeLinear.IsUnipotent
      (LocalDensityMass.AffineEtaleReduction.affine (A := K) H) := by
  intro W _ _ _ _ N c s
  obtain ⟨w, hw, hc⟩ := h W N c s
  exact ⟨w, hw, (nativeComodule_coact_eq_iff H c s w).mp hc⟩

end

end LocalDensityMass.Foundations.ReductiveGroups
