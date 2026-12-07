import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DynamicSmooth
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellLocalSmoothness

/-! # The big cell at the identity (background for Milne 17.61(a))

The local criterion `formallySmooth_bigCell_localization_unipotentOpposite_parabolic` took
formal smoothness of `O(U(l⁻¹))` and `O(P(l))` as explicit premises. `DynamicSmooth`
proves both from formal smoothness of `H`. So, for `K` a field and `H` formally smooth and
essentially of finite type over `K`, the local ring of `O(U(l⁻¹)) ⊗[K] O(P(l))` at the kernel of
`ε ⊗ ε` is formally smooth over `H` through `μ*`: local formal smoothness at the identity. This
is ring-level; it is not scheme smoothness of `μ`.
-/

open TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section LocalSmoothness

attribute [local instance] RingHom.ker_isPrime

universe u

variable {K : Type u} {H : Type*} [Field K] [CommRing H] [_root_.HopfAlgebra K H]

/-- **Local formal smoothness of `μ : U(l⁻¹) × P(l) → G` at the identity.** For a field `K` and
`H` formally smooth and essentially of finite type over `K`, the local ring `S` of
`O(U(l⁻¹)) ⊗[K] O(P(l))` at the kernel of `ε ⊗ ε` is formally smooth over `H` through `μ*`.
No other premise. -/
theorem formallySmooth_bigCell_localization_of_formallySmooth
    (l : H →ₐc[K] LaurentPolynomial K)
    [Algebra.FormallySmooth K H] [Algebra.EssFiniteType K H]
    (S : Type*) [CommRing S]
    [Algebra ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[K]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) S] [Algebra K S]
    [IsScalarTower K ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
      l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
      l).toIdeal)) S]
    [IsLocalization.AtPrime S (RingHom.ker (bigCellCounit _ _
      (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l)))] :
    letI : Algebra H S := ((algebraMap ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)) S).comp
      (bigCellComul (R := K) (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
        (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
        H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal))).toAlgebra
    Algebra.FormallySmooth H S := by
  have : Algebra.FormallySmooth K
      (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) :=
    formallySmooth_quotient_unipotentDefiningHopfIdeal l.oppositeCocharacter
  have : Algebra.FormallySmooth K
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) :=
    formallySmooth_quotient_parabolicDefiningHopfIdeal l
  exact formallySmooth_bigCell_localization_unipotentOpposite_parabolic l S

/-- `formallySmooth_bigCell_localization_of_formallySmooth` for `S = Localization.AtPrime`. -/
theorem formallySmooth_bigCell_localizationAtPrime_of_formallySmooth
    (l : H →ₐc[K] LaurentPolynomial K)
    [Algebra.FormallySmooth K H] [Algebra.EssFiniteType K H] :
    letI : Algebra H (Localization.AtPrime (RingHom.ker (bigCellCounit _ _
        (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l)))) :=
      ((algebraMap ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)) (Localization.AtPrime (RingHom.ker (bigCellCounit _ _
        (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l))))).comp
      (bigCellComul (R := K) (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
        (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
        H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal))).toAlgebra
    Algebra.FormallySmooth H (Localization.AtPrime (RingHom.ker (bigCellCounit _ _
      (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l)))) :=
  formallySmooth_bigCell_localization_of_formallySmooth l _

end LocalSmoothness

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
