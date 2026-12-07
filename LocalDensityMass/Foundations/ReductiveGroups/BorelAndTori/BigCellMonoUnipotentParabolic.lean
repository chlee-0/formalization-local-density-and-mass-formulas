import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellMono
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.OppositeUnipotentParabolic

/-! # `U(l⁻¹) × P(l) → G` is a monomorphism (background for Milne 17.61(a))

For a cocharacter `l` of `G = Spec H` over a commutative ring `R`, multiplication of points of
`U(l⁻¹)` by points of `P(l)` is injective, because `U(l⁻¹) ∩ P(l) = e` on points with values in
every commutative `R`-algebra (`unipotent_opposite_inf_parabolic`). Hence `μ*` (for the
whole defining ideals) is an epimorphism in `CommRingCat`, and `Spec μ*` is a monomorphism of
schemes.
-/

open WithConv TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

/-- Two subgroups meeting trivially: `a b = a' b'` with `a, a' ∈ U` and `b, b' ∈ P` forces
`a = a'` and `b = b'`. -/
theorem eq_and_eq_of_mul_eq_of_inf_eq_bot {R H C : Type*} [CommRing R] [CommRing H]
    [_root_.HopfAlgebra R H] [CommRing C] [Algebra R C]
    (U P : Subgroup (WithConv (H →ₐ[R] C))) (hUP : U ⊓ P = ⊥) (a a' b b' : H →ₐ[R] C)
    (ha : toConv a ∈ U) (ha' : toConv a' ∈ U) (hb : toConv b ∈ P) (hb' : toConv b' ∈ P)
    (h : toConv a * toConv b = toConv a' * toConv b') : a = a' ∧ b = b' := by
  have hx : (toConv a')⁻¹ * toConv a = toConv b' * (toConv b)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
  have hU : (toConv a')⁻¹ * toConv a ∈ U := U.mul_mem (U.inv_mem ha') ha
  have hP : (toConv a')⁻¹ * toConv a ∈ P := hx ▸ P.mul_mem hb' (P.inv_mem hb)
  have h1 : (toConv a')⁻¹ * toConv a = 1 := by
    have hmem : (toConv a')⁻¹ * toConv a ∈ U ⊓ P := ⟨hU, hP⟩
    rw [hUP] at hmem
    exact Subgroup.mem_bot.mp hmem
  have haa : toConv a' = toConv a := inv_mul_eq_one.mp h1
  have hbb : toConv b' = toConv b := mul_inv_eq_one.mp (hx ▸ h1)
  exact ⟨(congrArg ofConv haa).symm, (congrArg ofConv hbb).symm⟩

section Points

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- A point killing the whole defining ideal of `U(l)` lies in `U(l)`. -/
theorem mem_unipotent_of_forall_mem_eq_zero (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (a : H →ₐ[R] C)
    (ha : ∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l).toIdeal, a x = 0) :
    toConv a ∈ Cocharacter.unipotent C l := by
  have hq : toConv a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (BialgHom.unipotentDefiningHopfIdeal l) (CommAlgCat.of R C) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact ha x (HopfIdeal.mem_toIdeal.mpr hx)
  rwa [BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hq

/-- A point killing the whole defining ideal of `P(l)` lies in `P(l)`. -/
theorem mem_parabolic_of_forall_mem_eq_zero (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (b : H →ₐ[R] C)
    (hb : ∀ x ∈ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, b x = 0) :
    toConv b ∈ Cocharacter.parabolic C l := by
  have hq : toConv b ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (Cocharacter.parabolicDefiningHopfIdeal l) (CommAlgCat.of R C) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact hb x (HopfIdeal.mem_toIdeal.mpr hx)
  rwa [Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hq

/-- **Multiplication `U(l⁻¹) × P(l) → G` is injective on points** with values in every
commutative `R`-algebra. -/
theorem mul_injective_unipotentOpposite_parabolic (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (a a' b b' : H →ₐ[R] C)
    (ha : ∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal, a x = 0)
    (ha' : ∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal, a' x = 0)
    (hb : ∀ x ∈ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, b x = 0)
    (hb' : ∀ x ∈ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, b' x = 0)
    (h : toConv a * toConv b = toConv a' * toConv b') : a = a' ∧ b = b' :=
  eq_and_eq_of_mul_eq_of_inf_eq_bot _ _ (unipotent_opposite_inf_parabolic l C) a a' b b'
    (mem_unipotent_of_forall_mem_eq_zero _ a ha) (mem_unipotent_of_forall_mem_eq_zero _ a' ha')
    (mem_parabolic_of_forall_mem_eq_zero l b hb) (mem_parabolic_of_forall_mem_eq_zero l b' hb') h

end Points

section Scheme

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- **`μ* : O(G) → O(U(l⁻¹)) ⊗[R] O(P(l))` is an epimorphism in `CommRingCat`.** -/
theorem epi_bigCellComul_unipotentOpposite_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    CategoryTheory.Epi (CommRingCat.ofHom (bigCellComul (R := R)
      (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
      (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
      H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
        (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) :=
  epi_bigCellComul _ _ fun _ _ _ a a' b b' ha ha' hb hb' h ↦
    mul_injective_unipotentOpposite_parabolic l a a' b b' ha ha' hb hb' h

/-- **Multiplication `U(l⁻¹) × P(l) → G` is a monomorphism of schemes**, for any
commutative ring `R`, Hopf algebra `H` and cocharacter `l`; whole defining ideals. -/
theorem mono_spec_bigCellComul_unipotentOpposite_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    CategoryTheory.Mono (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (bigCellComul (R := R)
      (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
      (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
      H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
        (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)))) :=
  mono_spec_bigCellComul _ _ fun _ _ _ a a' b b' ha ha' hb hb' h ↦
    mul_injective_unipotentOpposite_parabolic l a a' b b' ha ha' hb hb' h

end Scheme

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
