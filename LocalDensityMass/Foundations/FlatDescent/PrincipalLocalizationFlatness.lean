import LocalDensityMass.Foundations.AffineGeometry.Coordinates.LocalizedPolynomialCoordinates

/-! Flatness of the exact principal-localization coordinate map transfers to
any localization carriers, through both canonical algebra equivalences. -/
noncomputable section
namespace LocalDensityMass.PrincipalLocalizationFlatness
variable (B R : Type*) [CommRing B] [CommRing R] [Algebra B R] (a : B)
  (S T : Type*) [CommRing S] [CommRing T] [Algebra B S] [Algebra R T]
  [IsLocalization.Away a S] [IsLocalization.Away (algebraMap B R a) T]

/-- Whole receiving map, with both coefficient maps, is conjugate to
the retained canonical localization map. -/
theorem map_square :
    IsLocalization.Away.map S T (algebraMap B R) a =
      (IsLocalization.algEquiv (Submonoid.powers (algebraMap B R a))
        (Localization.Away (algebraMap B R a)) T).toRingHom.comp
      ((LocalizedPolynomialCoordinates.coordinateMap B R a).toRingHom.comp
        (IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) S).symm.toRingHom) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  ext b
  simp only [RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  change algebraMap R T (algebraMap B R b) =
    (IsLocalization.algEquiv (Submonoid.powers (algebraMap B R a))
      (Localization.Away (algebraMap B R a)) T)
      (LocalizedPolynomialCoordinates.coordinateMap B R a
        ((IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) S).symm
          (algebraMap B S b)))
  rw [AlgEquiv.commutes, LocalizedPolynomialCoordinates.coordinateMap_coefficient,
    IsScalarTower.algebraMap_apply B R (Localization.Away (algebraMap B R a)),
    AlgEquiv.commutes]

/-- Flat, without identifying a module-flat scalar action implicitly. -/
theorem flat_map
    (h : RingHom.Flat (LocalizedPolynomialCoordinates.coordinateMap B R a).toRingHom) :
    RingHom.Flat (IsLocalization.Away.map S T (algebraMap B R) a) := by
  rw [map_square B R a S T]
  exact (RingHom.Flat.of_bijective
    (IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) S).symm.bijective).comp h |>.comp
      (RingHom.Flat.of_bijective
        (IsLocalization.algEquiv (Submonoid.powers (algebraMap B R a))
          (Localization.Away (algebraMap B R a)) T).bijective)
end LocalDensityMass.PrincipalLocalizationFlatness
