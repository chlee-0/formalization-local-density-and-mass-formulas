import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

/-! # `U(λ⁻¹) ∩ P(λ)` is trivial (background for Milne 17.61(a))

For any commutative ring `R`, commutative Hopf algebra `H` and cocharacter `λ`:
* `unipotent_opposite_inf_parabolic`: on points with values in every commutative `R`-algebra,
 `U(λ⁻¹)(A) ∩ P(λ)(A) = 1`;
* `unipotentDefiningHopfIdeal_opposite_sup_parabolicDefiningHopfIdeal`: as whole Hopf ideals,
 `I(U(λ⁻¹)) ⊔ I(P(λ))` is the augmentation ideal, so the scheme-theoretic intersection is the
 trivial group.

This is one input of Milne 13.33(d) (the big cell). It does not prove the open immersion or
connectedness.
-/

open WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- **Points: `U(λ⁻¹) ∩ P(λ) = 1`**, over every commutative `R`-algebra. -/
theorem unipotent_opposite_inf_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    (A : Type w) [CommRing A] [Algebra R A] :
    Cocharacter.unipotent A l.oppositeCocharacter ⊓ Cocharacter.parabolic A l = ⊥ := by
  refine le_antisymm (fun g hg => ?_) bot_le
  obtain ⟨hU, hP⟩ := Subgroup.mem_inf.mp hg
  have hP' : g ∈ Cocharacter.parabolic A l.oppositeCocharacter :=
    Cocharacter.unipotent_le_parabolic hU
  have hL : g ∈ Cocharacter.levi A l := by
    rw [← Cocharacter.parabolic_inf_oppositeCocharacter l]
    exact Subgroup.mem_inf.mpr ⟨hP, hP'⟩
  have hL' : g ∈ Cocharacter.levi A l.oppositeCocharacter := by
    rw [Cocharacter.levi_oppositeCocharacter]
    exact hL
  rw [← Cocharacter.unipotent_inf_levi (A := A) (l := l.oppositeCocharacter)]
  exact Subgroup.mem_inf.mpr ⟨hU, hL'⟩

/-- **Whole ideals: `U(λ⁻¹) ∩ P(λ) = e`.** The join of the two defining Hopf ideals is the
augmentation ideal. -/
theorem unipotentDefiningHopfIdeal_opposite_sup_parabolicDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter ⊔
        Cocharacter.parabolicDefiningHopfIdeal l = HopfIdeal.augmentation R H := by
  refine le_antisymm (HopfIdeal.le_augmentation R H _) ?_
  have hq : toConv (Ideal.Quotient.mkₐ R (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter ⊔ Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
        (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter ⊔
          Cocharacter.parabolicDefiningHopfIdeal l)
        (CommAlgCat.of R (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter ⊔
          Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx)
  rw [CommHopfAlgCat.quotientPointsSubgroup_sup,
    BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    unipotent_opposite_inf_parabolic] at hq
  have h1 := Subgroup.mem_bot.mp hq
  intro x hx
  have hc : Coalgebra.counit (R := R) x = 0 := (HopfIdeal.mem_augmentation R H).mp hx
  have hx0 : Ideal.Quotient.mkₐ R (BialgHom.unipotentDefiningHopfIdeal
      l.oppositeCocharacter ⊔ Cocharacter.parabolicDefiningHopfIdeal l).toIdeal x = 0 := by
    have h2 := congrArg (fun p : WithConv (H →ₐ[R] _) => p.ofConv x) h1
    simp only [ofConv_toConv] at h2
    rw [h2]
    change algebraMap R _ (Coalgebra.counit (R := R) x) = 0
    rw [hc, map_zero]
  exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
