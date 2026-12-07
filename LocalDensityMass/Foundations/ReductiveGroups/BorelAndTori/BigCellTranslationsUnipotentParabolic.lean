import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellTranslations
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BigCellMonoUnipotentParabolic
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellLocalSmoothness

/-! # Translations of `U(l⁻¹) × P(l)` (background for Milne 17.61(a))

For a cocharacter `l` of `G = Spec H` over a commutative ring `R` and the whole defining ideals
`I(U(l⁻¹))`, `I(P(l))`: left translation by an `R`-point of `U(l⁻¹)` preserves `I(U(l⁻¹))`, right
translation by an `R`-point of `P(l)` preserves `I(P(l))` (the points form subgroups, `quotientPointsSubgroup_*` lemmas), and convolution inverses stay inside (the antipode preserves
Hopf ideals). Hence every `R`-point of `U(l⁻¹) × P(l)` is moved to the identity by a translation
pair compatible with `μ*`.
-/

open WithConv TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Points

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- A point of `U(l)` kills the whole defining ideal of `U(l)`. -/
theorem forall_mem_eq_zero_of_mem_unipotent (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (a : H →ₐ[R] C) (ha : toConv a ∈ Cocharacter.unipotent C l) :
    ∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l).toIdeal, a x = 0 := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at ha
  intro x hx
  exact ha x (HopfIdeal.mem_toIdeal.mp hx)

/-- A point of `P(l)` kills the whole defining ideal of `P(l)`. -/
theorem forall_mem_eq_zero_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (b : H →ₐ[R] C) (hb : toConv b ∈ Cocharacter.parabolic C l) :
    ∀ x ∈ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, b x = 0 := by
  rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hb
  intro x hx
  exact hb x (HopfIdeal.mem_toIdeal.mp hx)

/-- **Translation stability** of the whole ideals of `U(l⁻¹)` and `P(l)`. -/
theorem translationStable_unipotentOpposite_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    TranslationStable (R := R)
      (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
      (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal where
  left u hu x hx := by
    have h1 : toConv (scalarPoint (C := H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) u) ∈
        Cocharacter.unipotent _ l.oppositeCocharacter :=
      mem_unipotent_of_forall_mem_eq_zero _ _ fun y hy ↦ by simp [scalarPoint, hu y hy]
    have h2 : toConv (Ideal.Quotient.mkₐ R (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ∈ Cocharacter.unipotent _ l.oppositeCocharacter :=
      mem_unipotent_of_forall_mem_eq_zero _ _ fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have h3 : toConv ((Ideal.Quotient.mkₐ R (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal).comp (leftTranslation u)) ∈
        Cocharacter.unipotent _ l.oppositeCocharacter := by
      rw [comp_leftTranslation]
      exact Subgroup.mul_mem _ h1 h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp (forall_mem_eq_zero_of_mem_unipotent _ _ h3 x hx)
  left_inv u hu x hx := by
    change u (_root_.HopfAlgebraStruct.antipode R x) = 0
    exact hu _ (HopfIdeal.mem_toIdeal.mpr (HopfIdeal.antipode_mem _ (HopfIdeal.mem_toIdeal.mp hx)))
  right p hp x hx := by
    have h1 : toConv (scalarPoint (C := H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
        p) ∈ Cocharacter.parabolic _ l :=
      mem_parabolic_of_forall_mem_eq_zero _ _ fun y hy ↦ by simp [scalarPoint, hp y hy]
    have h2 : toConv (Ideal.Quotient.mkₐ R (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) ∈
        Cocharacter.parabolic _ l :=
      mem_parabolic_of_forall_mem_eq_zero _ _ fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have h3 : toConv ((Ideal.Quotient.mkₐ R (Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal).comp (rightTranslation p)) ∈ Cocharacter.parabolic _ l := by
      rw [comp_rightTranslation]
      exact Subgroup.mul_mem _ h2 h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (forall_mem_eq_zero_of_mem_parabolic _ _ h3 x hx)
  right_inv p hp x hx := by
    change p (_root_.HopfAlgebraStruct.antipode R x) = 0
    exact hp _ (HopfIdeal.mem_toIdeal.mpr (HopfIdeal.antipode_mem _ (HopfIdeal.mem_toIdeal.mp hx)))

/-- **Translation pairs for `U(l⁻¹) × P(l) → G`**: every `R`-point `e` of `U(l⁻¹) × P(l)` is
moved to the identity point `ε ⊗ ε` by ring automorphisms `τ` of `H` and `σ` of
`O(U(l⁻¹)) ⊗[R] O(P(l))` with `σ ∘ μ* = μ* ∘ τ`. -/
theorem exists_bigCell_translationPair_unipotentOpposite_parabolic
    (l : H →ₐc[R] LaurentPolynomial R)
    (e : (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
      (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) →ₐ[R] R) :
    ∃ (τ : H ≃+* H) (σ : (H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[R] (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal) ≃+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[R] (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)),
      (∀ x, σ (bigCellComul (R := R)
        (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
        (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal x) =
        bigCellComul (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
          (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal (τ x)) ∧
      ∀ y, e (σ y) = bigCellCounit _ _ (counit_eq_zero_of_mem_unipotentOpposite l)
        (counit_eq_zero_of_mem_parabolic l) y :=
  exists_bigCell_translationPair (translationStable_unipotentOpposite_parabolic l)
    (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l) e

end Points

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
