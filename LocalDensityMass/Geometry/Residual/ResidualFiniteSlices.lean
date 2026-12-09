import LocalDensityMass.Foundations.FiniteGroups.FiniteCoordinateGenericFree
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts

/-! Free finite-coordinate slices of the same base-field phi preimage.
Denominators depend on the finite slice; whole-algebra freeness is not asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K]

/-- Every finite family in the whole-preimage algebra has a genuinely
free localized span of the exact generic rank, with faithful old inclusion. -/
theorem residualProductField_finiteSlices :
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
        FiniteCoordinateGenericFree.HasFreeSlices B R := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := T.obj (L.residualProductTarget D)
  let X := (T.obj (L.componentResidueObject D m)).left
  let f := (T.map (L.residualProductMap D m hm)).left
  obtain ⟨V,hV,hI,hD,hN,_,_⟩ := L.residualProductMap_baseChange_integralChart D K m hm
  letI := hD
  letI := hN
  let B : Type u := Γ(H.left,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  exact ⟨V,hV,hI,hD,hN,FiniteCoordinateGenericFree.free_slices B R⟩

/-- Generic basis of each coordinate span spreads with every vector
value preserved by the same fraction comparison. No basis certificate received. -/
theorem residualProductField_finiteSliceBases :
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
        FiniteCoordinateGenericFree.HasSpreadBases B R := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := T.obj (L.residualProductTarget D)
  let X := (T.obj (L.componentResidueObject D m)).left
  let f := (T.map (L.residualProductMap D m hm)).left
  obtain ⟨V,hV,hI,hD,hN,_,_⟩ := L.residualProductMap_baseChange_integralChart D K m hm
  letI := hD
  letI := hN
  let B : Type u := Γ(H.left,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  exact ⟨V,hV,hI,hD,hN,FiniteCoordinateGenericFree.spread_bases B R⟩

end LocalDensityMass.BasedLattice
