import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelNormalizerFamily

/-! The passage from the whole Borel intersection to its reduced identity
component in the characteristic-two centralizer argument. -/

open TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]
  (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
  (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
  {X : Type u} [CommGroup X] (π : L →ₐc[K] MonoidAlgebra K X)
  (hπ : Function.Surjective π)
  (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))

include hL hπ hT

/-- When the whole maximal-torus centralizer lies in a closed subgroup,
it lies in the reduced identity component of that subgroup. -/
theorem radical_identityComponent_le_centralizer
    (I : HopfIdeal K L) (hI : I ≤ BialgHom.centralizerHopfIdeal π) :
    I.identityComponent.toIdeal.radical ≤ (BialgHom.centralizerHopfIdeal π).toIdeal := by
  have hConnected :=
    Milne1761.geometricallyConnected_quotient_centralizer_of_isMaximalTorus L hL π hπ hT
  have hComponent := Milne1761.identityComponent_le_of_le hI hConnected
  have : Algebra.Smooth K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)) :=
    (smoothCommHopfAlgProperty_iff _).mp (Milne1761.smooth_quotient_centralizer L π)
  have hReduced : IsReduced ((L : Type u) ⧸ (BialgHom.centralizerHopfIdeal π).toIdeal) :=
    TauCeti.isReduced_of_smooth K _
  exact ((Ideal.isRadical_iff_quotient_reduced _).mpr hReduced).radical_le_iff.mpr
    (HopfIdeal.toIdeal_le_toIdeal.mpr hComponent)

/-- If the reduced identity component of the Borel intersection is
contained in the torus, the whole centralizer is contained in the torus. -/
theorem ker_le_centralizer_of_borelIntersection_charTwo [CharP K 2]
    (I : HopfIdeal K L)
    (hIntersection : I.toIdeal =
      ⨆ B : Milne1761.BorelNormalizerFamily.borelsContaining L
          (HopfIdeal.kerOfSurjective π hπ), B.val.toIdeal)
    (hIdentity : (HopfIdeal.kerOfSurjective π hπ).toIdeal ≤
      I.identityComponent.toIdeal.radical) :
    HopfIdeal.kerOfSurjective π hπ ≤ BialgHom.centralizerHopfIdeal π := by
  have hI : I ≤ BialgHom.centralizerHopfIdeal π := by
    apply HopfIdeal.toIdeal_le_toIdeal.mp
    rw [hIntersection]
    exact iSup_le fun B => HopfIdeal.toIdeal_le_toIdeal.mpr
      (Milne1761.NilpotentBorelSolvability.centralizer_le_of_isBorel
        L π hπ hL hT B.property.1 B.property.2)
  exact HopfIdeal.toIdeal_le_toIdeal.mp
    (hIdentity.trans (radical_identityComponent_le_centralizer L hL π hπ hT I hI))

end LocalDensityMass.Foundations.ReductiveGroups
