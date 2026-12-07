import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellOpenImmersion
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LeviRetraction
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed

/-! # The Levi subgroup is connected (background for Milne 17.61(a))

For `K` algebraically closed, a smooth geometrically connected affine group
`G = Spec L` of finite type over `K` and any cocharacter `l`, the whole dynamic Levi subgroup
`Z(l) = Spec (L ⧸ I(Z(l)))` is geometrically connected (`geometricallyConnected_quotient_levi`).
The proof follows Milne 13.33.
* `Spec L` is irreducible (TauCeti `geometricallyConnectedCommHopfAlgProperty.irreducibleSpace`);
* the big cell `U(l⁻¹) × P(l) → G` is an open immersion, so the spectrum of
 `O(U(l⁻¹)) ⊗[K] O(P(l))` is irreducible, hence connected;
* `O(P(l)) → O(U(l⁻¹)) ⊗[K] O(P(l))` is injective, so `Spec O(P(l))` is connected;
* the Levi retraction passes connectedness to `Spec O(Z(l))`.
No reductivity premise. The quotient is not reduced first.
-/

open AlgebraicGeometry CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u

section Topology

/-- If `Spec B → Spec A` is an open immersion, `Spec A` is irreducible and `Spec B` is
nonempty, then `Spec B` is irreducible. -/
theorem irreducibleSpace_primeSpectrum_of_isOpenImmersion {A B : Type u} [CommRing A]
    [CommRing B] (f : A →+* B) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    [IrreducibleSpace (PrimeSpectrum A)] [Nonempty (PrimeSpectrum B)] :
    IrreducibleSpace (PrimeSpectrum B) := by
  have he := Scheme.Hom.isOpenEmbedding (Spec.map (CommRingCat.ofHom f))
  have : IrreducibleSpace (Spec (CommRingCat.of A)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum A))
  have : Nonempty (Spec (CommRingCat.of B)) := inferInstanceAs (Nonempty (PrimeSpectrum B))
  exact he.irreducibleSpace

/-- If `Spec (A ⊗[K] C) → Spec H` is an open immersion with `Spec H` irreducible and `A`, `C`
nontrivial, then `Spec C` is connected. -/
theorem connectedSpace_primeSpectrum_right_of_isOpenImmersion {K A C H : Type u} [Field K]
    [CommRing A] [CommRing C] [Algebra K A] [Algebra K C] [CommRing H] [Nontrivial A]
    [Nontrivial C] (f : H →+* A ⊗[K] C) (hf : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)))
    [IrreducibleSpace (PrimeSpectrum H)] :
    ConnectedSpace (PrimeSpectrum C) := by
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : C →ₐ[K] A ⊗[K] C) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K A).injective
  have : Nontrivial (A ⊗[K] C) := hinj.nontrivial
  have : Nonempty (PrimeSpectrum (A ⊗[K] C)) := inferInstance
  have : IrreducibleSpace (PrimeSpectrum (A ⊗[K] C)) :=
    irreducibleSpace_primeSpectrum_of_isOpenImmersion f
  have : ConnectedSpace (PrimeSpectrum (A ⊗[K] C)) :=
    connectedSpace_iff_univ.mpr (IrreducibleSpace.isIrreducible_univ _).isConnected
  exact RingHom.connectedSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.includeRight : C →ₐ[K] A ⊗[K] C).toRingHom hinj

end Topology

section Levi

variable {K H : Type u} [Field K] [IsAlgClosed K] [CommRing H] [_root_.HopfAlgebra K H]
  [Algebra.Smooth K H]

/-- **`P(l)` is connected** when `G` is irreducible (whole defining ideal). -/
theorem connectedSpace_quotient_parabolic_of_irreducibleSpace
    (l : H →ₐc[K] LaurentPolynomial K) [IrreducibleSpace (PrimeSpectrum H)] :
    ConnectedSpace (PrimeSpectrum (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) := by
  have : Nontrivial (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) :=
    (quotientCounit _ (counit_eq_zero_of_mem_unipotentOpposite l)).toRingHom.domain_nontrivial
  have : Nontrivial (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) :=
    (quotientCounit _ (counit_eq_zero_of_mem_parabolic l)).toRingHom.domain_nontrivial
  exact connectedSpace_primeSpectrum_right_of_isOpenImmersion (K := K)
    (bigCellComul (R := K)
      (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
      (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
      H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[K]
        (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))
    (isOpenImmersion_spec_bigCellComul_unipotentOpposite_parabolic l)

/-- **`Z(l)` is connected** when `G` is irreducible (whole defining ideal). -/
theorem connectedSpace_quotient_levi_of_irreducibleSpace
    (l : H →ₐc[K] LaurentPolynomial K) [IrreducibleSpace (PrimeSpectrum H)] :
    ConnectedSpace (PrimeSpectrum (H ⧸ (Cocharacter.leviDefiningHopfIdeal l).toIdeal)) := by
  have := connectedSpace_quotient_parabolic_of_irreducibleSpace l
  exact connectedSpace_quotient_levi_of_parabolic l

end Levi

/-- **Connectedness of the Levi subgroup (Milne 13.33).** For `K` algebraically closed and `G = Spec L` smooth,
geometrically connected and of finite type over `K`, the whole dynamic Levi subgroup of every
cocharacter is geometrically connected. -/
theorem geometricallyConnected_quotient_levi {K : Type u} [Field K] [IsAlgClosed K]
    (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (l : L →ₐc[K] LaurentPolynomial K) :
    geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (Cocharacter.leviDefiningHopfIdeal l)).obj := by
  have : IrreducibleSpace (PrimeSpectrum L) :=
    geometricallyConnectedCommHopfAlgProperty.irreducibleSpace K L.obj hL
  have h := connectedSpace_quotient_levi_of_irreducibleSpace (K := K) l
  exact (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr h

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
