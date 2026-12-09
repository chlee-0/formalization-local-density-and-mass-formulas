import LocalDensityMass.Foundations.AffineGeometry.Morphisms.LocalizedStandardRepresentatives
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts

/-! Same ANY-field phi chart localized unit-leading reduction/
whole receiving polynomial surjectivity/unique standard representatives for
every element of entire old preimage localization. Basis/Flat not asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K]

/-- Public constructs all prior localized relations/squares and unique
standard representatives for entire receiving preimage algebra. -/
theorem residualProductField_standardRepresentatives :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    let H := T.obj (L.residualProductTarget D)
    let X := (T.obj (L.componentResidueObject D m)).left
    let f := (T.map (L.residualProductMap D m hm)).left
    ∃ V : H.left.affineOpens, (V.1 : Set H.left).Nonempty ∧ IsIntegral V.1.toScheme ∧
      ∃ hD : IsDomain Γ(H.left,V.1), ∃ hN : IsNoetherianRing Γ(H.left,V.1),
        letI := hD
        letI := hN
        let B : Type u := Γ(H.left,V.1)
        let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
        letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
        LocalizedStandardRepresentatives.HasStandardRepresentatives B R (FractionRing B) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := T.obj (L.residualProductTarget D)
  let X := (T.obj (L.componentResidueObject D m)).left
  let f := (T.map (L.residualProductMap D m hm)).left
  obtain ⟨V,hV,hI,hD,hN,_,hFT⟩ := L.residualProductMap_baseChange_integralChart D K m hm
  letI := hD
  letI := hN
  let B : Type u := Γ(H.left,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp hFT
  exact ⟨V,hV,hI,hD,hN,LocalizedStandardRepresentatives.own_representatives B R (FractionRing B)⟩
end LocalDensityMass.BasedLattice
