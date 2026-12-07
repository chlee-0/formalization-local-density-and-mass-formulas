import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.OpenImmersionOfTranslations
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BigCellTranslationsUnipotentParabolic
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellLocalSmoothnessUnconditional

/-! # The big cell is open (background for Milne 17.61(a))

For `K` algebraically closed, a smooth affine group `G = Spec H` of finite type over `K`
(`Algebra.Smooth K H`) and any cocharacter `l`, the multiplication `U(l⁻¹) × P(l) → G` (whole
defining ideals) is an open immersion of schemes (Milne 13.33(d)/(e)): local formal
smoothness at the identity, translation pairs and the monomorphism, assembled by
`isOpenImmersion_of_translations`. No connectedness or reductivity premise.
-/

open AlgebraicGeometry CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section BigCell

attribute [local instance] RingHom.ker_isPrime

universe u

variable {K H : Type u} [Field K] [IsAlgClosed K] [CommRing H] [_root_.HopfAlgebra K H]
  [Algebra.Smooth K H]

/-- The assembly for arbitrary ideals `I₁, I₂`; `h0` is
stated in the form of `formallySmooth_bigCell_localizationAtPrime_of_formallySmooth`. -/
private theorem isOpenImmersion_spec_bigCellComul_aux (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := K) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := K) x = 0)
    [Algebra.FiniteType K ((H ⧸ I₁) ⊗[K] (H ⧸ I₂))]
    (h0 : letI : Algebra H (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂))) :=
      ((algebraMap ((H ⧸ I₁) ⊗[K] (H ⧸ I₂))
        (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂)))).comp
        (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))).toAlgebra
      Algebra.FormallySmooth H (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂))))
    (htrans : ∀ e : (H ⧸ I₁) ⊗[K] (H ⧸ I₂) →ₐ[K] K,
      ∃ (τ : H ≃+* H) (σ : (H ⧸ I₁) ⊗[K] (H ⧸ I₂) ≃+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂)),
        (∀ x, σ (bigCellComul (R := K) I₁ I₂ x) = bigCellComul I₁ I₂ (τ x)) ∧
          ∀ y, e (σ y) = bigCellCounit I₁ I₂ h₁ h₂ y)
    (hmono : Mono (Spec.map (CommRingCat.ofHom
      (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂)))) := by
  refine isOpenImmersion_of_translations (bigCellComul (R := K) I₁ I₂)
    (bigCellCounit I₁ I₂ h₁ h₂) ?_ htrans hmono
  exact h0

/-- **The big cell is open (Milne 13.33(d)/(e)).** For `K` algebraically closed and `G = Spec H`
smooth of finite type over `K`, multiplication `U(l⁻¹) × P(l) → G` is an open immersion. -/
theorem isOpenImmersion_spec_bigCellComul_unipotentOpposite_parabolic
    (l : H →ₐc[K] LaurentPolynomial K) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (bigCellComul (R := K)
      (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
      (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
      H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[K]
        (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)))) := by
  have : Algebra.FiniteType K
      ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[K]
        (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) :=
    Algebra.FiniteType.trans
      (S := H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
      inferInstance inferInstance
  refine isOpenImmersion_spec_bigCellComul_aux
    (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
    (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal
    (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l) ?_ ?_ ?_
  · exact formallySmooth_bigCell_localizationAtPrime_of_formallySmooth l
  · exact fun e ↦ exists_bigCell_translationPair_unipotentOpposite_parabolic l e
  · exact mono_spec_bigCellComul_unipotentOpposite_parabolic l


end BigCell

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
