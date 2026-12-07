import LocalDensityMass.Geometry.Residual.ResidualProductGeometricSmooth
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedOpenGroupImageCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import Mathlib.Topology.Connected.Clopen

/-! Same geometric phi image and its connected components.
Gamma-Spec adapters supply no particular flatness or surjectivity premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass
attribute [local instance] Over.cartesianMonoidalCategory

private theorem affineGroupImage_clopen {k : Type u} [Field k] [IsAlgClosed k]
    {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
    [IsAffine G.left] [IsAffine H.left]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (f : G ⟶ H) [IsMonHom f] [Flat f.left] : IsClopen (Set.range f.left) := by
  let R := NaiveOrthogonal.globalRing H
  let S := NaiveOrthogonal.globalRing G
  let iG := ComponentAffine.globalIso G
  let iH := ComponentAffine.globalIso H
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType H
  letI : Algebra.FiniteType k S := ComponentAffine.globalFiniteType G
  letI : GrpObj (AffineEtaleReduction.affine (A := k) S) := GrpObj.ofIso iG
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) := GrpObj.ofIso iH
  letI : IsMonHom iG.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom iG.inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom iH.hom := CategoryTheory.isMonHom_ofIso _
  let fΓ := AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f)
  have he : fΓ = iG.inv ≫ f ≫ iH.hom := AffineFieldFlat.coordinate_expression f
  letI : IsMonHom fΓ := by
    rw [he]
    infer_instance
  letI : Flat fΓ.left := by
    rw [he]
    change Flat (iG.inv.left ≫ f.left ≫ iH.hom.left)
    infer_instance
  have h := ConnectedOpenGroupImage.image_clopen R S fΓ 1
  have hone : fΓ ≫ (GrpObj.mulRight
      (1 : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶
        AffineEtaleReduction.affine (A := k) R)).hom = fΓ := by
    simp only [Hom.one_def, toUnit_unit, Category.id_comp, GrpObj.mulRight_one,
      Iso.refl_hom, Category.comp_id]
  rw [ConnectedOpenGroupImage.image, hone] at h
  have hpre := h.preimage iH.hom.left.continuous
  have hset : iH.hom.left ⁻¹' Set.range fΓ.left = Set.range f.left := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨iG.inv.left x, iH.hom.left.homeomorph.injective ?_⟩
      have hx' : fΓ.left x = iH.hom.left y := hx
      rw [he] at hx'
      exact hx'
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := iG.inv.left.homeomorph.surjective x
      change iG.inv.left z = x at hz
      refine ⟨z, ?_⟩
      rw [he]
      change iH.hom.left (f.left (iG.inv.left z)) = iH.hom.left (f.left x)
      rw [hz]
  exact hset ▸ hpre

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
local instance f07OpenImageSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance f07OpenImageTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance f07OpenImagePhiHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm

/-- The image is the entire underlying image of same geometric phi. -/
theorem residualProduct_geometric_image_clopen_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    IsClopen (Set.range
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.residualProductMap D m hm)).left) := by
  let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  letI : GrpObj (B.obj (L.componentResidueObject D m)) := Functor.grpObjObj
  letI : GrpObj (B.obj (L.residualProductTarget D)) := Functor.grpObjObj
  letI : IsMonHom (B.map (L.residualProductMap D m hm)) := inferInstance
  have hg := L.residualProductField_smoothGeometry D m hm K
  letI : IsAffine (B.obj (L.componentResidueObject D m)).left := hg.1
  letI : Smooth (B.obj (L.componentResidueObject D m)).hom := hg.2.1
  letI : IsAffine (B.obj (L.residualProductTarget D)).left := hg.2.2.1
  letI : Smooth (B.obj (L.residualProductTarget D)).hom := hg.2.2.2
  letI : Smooth (B.map (L.residualProductMap D m hm)).left :=
    L.residualProduct_geometric_smooth_of_smoothness D m hm K Smoothness
  exact affineGroupImage_clopen (B.map (L.residualProductMap D m hm))

/-- The target geometric identity component lies in the image. -/
theorem residualProduct_geometric_identityComponent_subset_image_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    let H := B.obj (L.residualProductTarget D)
    letI : GrpObj H := Functor.grpObjObj
    connectedComponent (η[H].left (closedPoint K)) ⊆
      Set.range (B.map (L.residualProductMap D m hm)).left := by
  let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let G := B.obj (L.componentResidueObject D m)
  let H := B.obj (L.residualProductTarget D)
  letI : GrpObj G := Functor.grpObjObj
  letI : GrpObj H := Functor.grpObjObj
  letI : IsMonHom (B.map (L.residualProductMap D m hm)) := inferInstance
  apply (L.residualProduct_geometric_image_clopen_of_smoothness D m hm K Smoothness).connectedComponent_subset
  refine ⟨η[G].left (closedPoint K), ?_⟩
  have he : η[G] ≫ B.map (L.residualProductMap D m hm) = η[H] :=
    IsMonHom.one_hom _
  exact congrArg (fun q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H =>
    q.left (closedPoint K)) he

/-- Every whole component through an image point stays inside the image. -/
theorem residualProduct_geometric_image_component_saturated_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    ∀ x : (B.obj (L.componentResidueObject D m)).left,
      connectedComponent ((B.map (L.residualProductMap D m hm)).left x) ⊆
        Set.range (B.map (L.residualProductMap D m hm)).left := by
  intro B x
  exact (L.residualProduct_geometric_image_clopen_of_smoothness D m hm K Smoothness).connectedComponent_subset
    ⟨x, rfl⟩

end BasedLattice
end LocalDensityMass
