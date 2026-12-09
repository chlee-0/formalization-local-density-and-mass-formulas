import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGeometryBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteAffineProducts
import LocalDensityMass.Geometry.Residual.ResidualQuadraticGeometryBasic
import LocalDensityMass.Geometry.Residual.ResidualProduct

/-! Affineness and finite type of the same residual product and source.
These properties are derived from the retained schemes and carrier rings. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Literal finite categorical product is affine and locally of finite type;
no product/coordinate or finite-support certificate is supplied. -/
theorem residualProduct_geometry : IsAffine (L.residualProductTarget D).left ∧
    LocallyOfFiniteType (L.residualProductTarget D).hom := by
  apply FiniteAffineProduct.properties
  · intro i
    exact (L.residualReducedQuadratic_geometry D i.val).1
  · intro i
    exact (L.residualReducedQuadratic_geometry D i.val).2

/-- The same phi is genuinely affine/quasi-compact/locally finite type. -/
theorem residualProductMap_affine_quasiCompact_locallyOfFiniteType [IsAdicComplete (maximalIdeal A) A]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsAffineHom (L.residualProductMap D m hm).left ∧
      QuasiCompact (L.residualProductMap D m hm).left ∧
      LocallyOfFiniteType (L.residualProductMap D m hm).left := by
  letI := (L.residualProduct_geometry D).1
  letI := (L.componentResidue_geometry D m).1
  letI := (L.componentResidue_geometry D m).2
  have hw : (L.residualProductMap D m hm).left ≫ (L.residualProductTarget D).hom =
      L.componentResidueProjection D m := Over.w (L.residualProductMap D m hm)
  have hf : LocallyOfFiniteType ((L.residualProductMap D m hm).left ≫
      (L.residualProductTarget D).hom) := hw.symm ▸ inferInstance
  letI := hf
  have hAff : IsAffineHom (L.residualProductMap D m hm).left :=
    @isAffineHom_of_isAffine _ _ (L.residualProductMap D m hm).left
      (L.componentResidue_geometry D m).1 (L.residualProduct_geometry D).1
  letI := hAff
  exact ⟨hAff,inferInstance,locallyOfFiniteType_of_comp (L.residualProductMap D m hm).left (L.residualProductTarget D).hom⟩
/-- Same target is locally Noetherian and Jacobson over the κ. -/
theorem residualProduct_noetherian_jacobson :
    IsLocallyNoetherian (L.residualProductTarget D).left ∧
      JacobsonSpace (L.residualProductTarget D).left := by
  letI := (L.residualProduct_geometry D).2
  exact ⟨@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of κ))
    (L.residualProductTarget D).hom inferInstance inferInstance,
    @LocallyOfFiniteType.jacobsonSpace _ (Spec (CommRingCat.of κ))
    (L.residualProductTarget D).hom inferInstance inferInstance⟩

/-- Phi is locally finitely presented: finite type over the Noetherian global coordinate ring, with no presentation certificate. -/
theorem residualProduct_finitePresentation [IsAdicComplete (maximalIdeal A) A]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    LocallyOfFinitePresentation (L.residualProductMap D m hm).left := by
  let X := (L.componentResidueObject D m).left
  let Y := (L.residualProductTarget D).left
  let f := (L.residualProductMap D m hm).left
  letI : IsAffine X := (L.componentResidue_geometry D m).1
  letI : IsAffine Y := (L.residualProduct_geometry D).1
  letI : IsLocallyNoetherian Y := (L.residualProduct_noetherian_jacobson D).1
  letI : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top Y⟩
  letI : LocallyOfFiniteType f := (L.residualProductMap_affine_quasiCompact_locallyOfFiniteType D m hm).2.2
  have ht : f.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr
  algebraize [f.appTop.hom]
  exact (Algebra.FinitePresentation.of_finiteType (R := Γ(Y, ⊤))
    (A := Γ(X, ⊤))).mp ht

/-- Chevalley gives the entire phi image as a constructible subset.
Surjectivity still needs to detect its complement from old geometric points. -/
theorem residualProduct_constructibleImage [IsAdicComplete (maximalIdeal A) A]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsConstructible (Set.range (L.residualProductMap D m hm).left) := by
  letI := (L.residualProduct_geometry D).1
  letI := (L.residualProductMap_affine_quasiCompact_locallyOfFiniteType D m hm).2.1
  letI := L.residualProduct_finitePresentation D m hm
  have h := (L.residualProductMap D m hm).left.isConstructible_image
    (IsConstructible.univ : IsConstructible (Set.univ : Set (L.componentResidueObject D m).left))
  simpa only [Set.image_univ] using h

end LocalDensityMass.BasedLattice
