import LocalDensityMass.Foundations.FlatDescent.AffineBasicOpenFlatness
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts
import LocalDensityMass.Geometry.Residual.ResidualFlatOpen
import LocalDensityMass.Lattice.LocalizedStandardBasis

/-! Same residual phi has an nonempty flat target open.
Gamma maps/canonical localization flatness/entire preimage are retained;
-TARGET translations and faithful field descent give Flat. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K]

/-- Chart and denominator give Flat of the Gamma scalar hom and the
entire preimage of its nonempty target basic open, over every field K/κ. -/
theorem residualProductField_flatBasicOpen :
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
        ∃ a : B, a ≠ 0 ∧ (H.left.basicOpen a : Set H.left).Nonempty ∧
          RingHom.Flat (LocalizedPolynomialCoordinates.coordinateMap B R a).toRingHom ∧
          f ⁻¹ᵁ H.left.basicOpen a = X.basicOpen (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl a) ∧
          RingHom.Flat (f.appLE (H.left.basicOpen a)
            (X.basicOpen (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl a)) (by simpa only [Scheme.Hom.app_eq_appLE] using (f.preimage_basicOpen a).symm.le)).hom ∧
          Flat (pullback.fst (H.left.basicOpen a).ι f) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := T.obj (L.residualProductTarget D)
  let X := (T.obj (L.componentResidueObject D m)).left
  let f := (T.map (L.residualProductMap D m hm)).left
  obtain ⟨V,hV,hI,hD,hN,hA,hFT⟩ := L.residualProductMap_baseChange_integralChart D K m hm
  letI := hD
  letI := hN
  let B : Type u := Γ(H.left,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp hFT
  obtain ⟨g,o,hdata⟩ := LocalizedStandardBasis.own_basis B R (FractionRing B)
  letI := o
  obtain ⟨_,_,s,p,a,ha,_,_,_,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,b,_,_,hFlat⟩ := hdata
  have hC : RingHom.Flat (LocalizedPolynomialCoordinates.coordinateMap B R a).toRingHom := hFlat
  letI := L.residualProductField_reduced D K
  have hW : (H.left.basicOpen a : Set H.left).Nonempty := by
    by_contra he
    exact ha ((basicOpen_eq_bot_iff a).mp
      ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))
  have hP : f ⁻¹ᵁ H.left.basicOpen a = X.basicOpen (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl a) := by
    simpa only [Scheme.Hom.app_eq_appLE] using f.preimage_basicOpen a
  exact ⟨V,hV,hI,hD,hN,a,ha,hW,hC,hP,
    AffineBasicOpenFlatness.flat_basicOpen_appLE f V.2 hA a hC,
    AffineBasicOpenFlatness.flat_basicOpen_pullback f V.2 hA a hC⟩

/-- Target open/whole scalar preimage flatness witness. -/
theorem residualProductField_nonemptyFlatOpen :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    ∃ V : (T.obj (L.residualProductTarget D)).left.Opens,
      (V : Set (T.obj (L.residualProductTarget D)).left).Nonempty ∧
      Flat (pullback.fst V.ι (T.map (L.residualProductMap D m hm)).left) := by
  obtain ⟨V,_,_,hD,hN,h⟩ := L.residualProductField_flatBasicOpen D m hm K
  letI := hD
  letI := hN
  obtain ⟨a,_,hW,_,_,_,hF⟩ := h
  exact ⟨_,hW,hF⟩

/-- General same phi Flat: closure open, translations/all-point
cover/OLD lifts and exact faithful field descent, with no received Flat premise. -/
theorem residualProduct_flat : Flat (L.residualProductMap D m hm).left := by
  exact (L.residualProduct_flat_iff_geometric_open D m hm (AlgebraicClosure κ)).mpr
    (L.residualProductField_nonemptyFlatOpen D m hm (AlgebraicClosure κ))

/-- Scheme surjectivity and Flat give the entire coordinate hom faithfully flat, without arbitrary-test point surjectivity. -/
theorem residualProduct_faithfullyFlat :
    (L.residualProductMap D m hm).left.appTop.hom.FaithfullyFlat :=
  (L.residualProduct_faithfullyFlat_iff_flat D m hm).mpr
    (L.residualProduct_flat D m hm)

/-- Every field pullback of same phi is flat. -/
theorem residualProductPullback_flat :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.residualProductMap D m hm)).left :=
  (L.residualProductPullback_flat_iff D m hm K).mpr
    (L.residualProduct_flat D m hm)

/-- Every retained scalar coordinate map is flat, with all old tensor values. -/
theorem residualProductFieldMap_flat :
    letI : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
      Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K) :=
      Algebra.TensorProduct.rightAlgebra
    Flat (AffineEtaleReduction.affineMap (L.residualProductFieldCoordinateMap D m hm K)).left := by
  letI : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  exact (L.residualProductFieldMap_flat_iff D m hm K).mpr
    (L.residualProduct_flat D m hm)

/-- ALL retained field-tensor coefficients define a genuinely faithfully flat
receiving coordinate hom. No arbitrary-test surjectivity is asserted. -/
theorem residualProductFieldCoordinateMap_faithfullyFlat :
    letI : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
      Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K) :=
      Algebra.TensorProduct.rightAlgebra
    (L.residualProductFieldCoordinateMap D m hm K).toRingHom.FaithfullyFlat := by
  letI : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (NaiveOrthogonal.globalRing (L.residualProductTarget D) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  exact flat_and_surjective_SpecMap_iff _ |>.mp
    ⟨L.residualProductFieldMap_flat D m hm K,
      L.residualProductFieldMap_surjective D m hm K⟩
end LocalDensityMass.BasedLattice
