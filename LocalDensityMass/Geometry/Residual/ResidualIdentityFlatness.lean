import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedOpenGroupImage
import LocalDensityMass.Geometry.Residual.ResidualFaithfulFlatness
import LocalDensityMass.Geometry.Residual.ResidualIdentityFactor

/-! Residual identity maps retain their full triangles.
Flatness and scheme surjectivity are constructed from prior geometry; arbitrary-test point surjectivity is not asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance identityFlatGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance identityFlatHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance identityFlatGGroupAffine : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance identityFlatHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance identityFlatGAffine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.identityKernelRing D m))))
local instance identityFlatHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
include hm in
def identityFlatGFT : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
  letI := L.identityKernelProjection_smooth D m hm
  infer_instance
local instance identityFlatMapHom : IsMonHom (L.identityResidualMapToIdentity D m hm) :=
  L.identityResidualMapToIdentity_isMonHom D m hm
local instance identityFlatHOpen : IsOpenImmersion (L.residualIdentityInclusion D).left :=
  L.residualIdentityInclusion_open D
local instance identityFlatGOpen : IsOpenImmersion (L.identityKernelInclusion D m).left :=
  L.identityKernelInclusion_open D m

/-- Phi flatness restricts to the identity and then
cancels through the target identity inclusion. -/
theorem identityResidualMapToIdentity_flat : Flat (L.identityResidualMapToIdentity D m hm).left := by
  let f := (L.identityResidualMapToIdentity D m hm).left
  let g := (L.residualIdentityInclusion D).left
  have hflat : Flat (L.identityResidualMap D m hm).left := by
    change Flat ((L.identityKernelInclusion D m).left ≫ (L.residualProductMap D m hm).left)
    letI := L.residualProduct_flat D m hm
    infer_instance
  have he : f ≫ g = (L.identityResidualMap D m hm).left :=
    congrArg (fun q => q.left) (L.identityResidualMapToIdentity_triangle D m hm)
  have hcomp : Flat (f ≫ g) := he.symm ▸ hflat
  have hp : IsPullback (𝟙 (L.identityKernelObject D m).left) f (f ≫ g) g :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact MorphismProperty.of_isPullback (P := @Flat) hp hcomp


/-- The restricted map is finitely presented over H0. -/
theorem identityResidualMapToIdentity_finitePresentation :
    LocallyOfFinitePresentation (L.identityResidualMapToIdentity D m hm).left :=
  by
    letI := L.identityFlatGFT D m hm
    exact AffineGroupFlatNeighborhood.map_finitePresentation _


local instance identityFlatQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance identityFlatQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance identityFlatQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
local instance identityFlatQHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- H0 is reduced through its open inclusion into same H. -/
theorem residualIdentity_reduced : IsReduced (L.residualIdentityObject D).left := by
  letI := L.residualProduct_reduced D
  exact isReduced_of_isOpenImmersion (L.residualIdentityInclusion D).left

variable (K : Type u) [Field K] [Algebra κ K]
local instance identityFlatFieldGGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)) :=
  Functor.grpObjObj
local instance identityFlatFieldHGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)) :=
  Functor.grpObjObj
local instance identityFlatFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) :=
  Functor.grpObjObj
include hm in
def identityFlatFieldGAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)).left :=
  by
    letI := L.identityFlatGFT D m hm
    exact (ConnectedOpenGroupImage.field_geometry (L.identityKernelObject D m) K).1
local instance identityFlatFieldHAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)).left :=
  (ConnectedOpenGroupImage.field_geometry (L.residualIdentityObject D) K).1
local instance identityFlatFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left :=
  (ConnectedOpenGroupImage.field_geometry (L.identityRightInvariantObject D m hm) K).1
include hm in
def identityFlatFieldGFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)).hom :=
  by
    letI := L.identityFlatGFT D m hm
    exact (ConnectedOpenGroupImage.field_geometry (L.identityKernelObject D m) K).2
local instance identityFlatFieldHFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)).hom :=
  (ConnectedOpenGroupImage.field_geometry (L.residualIdentityObject D) K).2
local instance identityFlatFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom :=
  (ConnectedOpenGroupImage.field_geometry (L.identityRightInvariantObject D m hm) K).2

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The retained H0 closure fibre is connected in the true pullback. -/
theorem residualIdentityClosure_connected : ConnectedSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.residualIdentityObject D)).left := by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualIdentityRing D)) := L.residualIdentityGroup D
  let i := LeftTensorGroup.iso (k := κ) (L.residualIdentityRing D) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.residualIdentityRing D)).left :=
    L.residualIdentity_geometricallyConnected D
  exact i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous

/-- Connected geometric H0 and the true open group image give scheme
surjectivity; field pullback reflects it to residue field. -/
theorem identityResidualMapToIdentity_surjective :
    Surjective (L.identityResidualMapToIdentity D m hm).left := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
  letI := L.identityFlatGFT D m hm
  letI := L.identityFlatFieldGAffine D m hm (AlgebraicClosure κ)
  letI := L.identityFlatFieldGFT D m hm (AlgebraicClosure κ)
  letI := L.residualIdentityClosure_connected D
  letI : Flat (T.map (L.identityResidualMapToIdentity D m hm)).left :=
    MorphismProperty.overPullbackMap (P := @Flat) _ _ (L.identityResidualMapToIdentity_flat D m hm)
  exact FieldPullbackSurjectivity.reflects _ (AlgebraicClosure κ)
    (ConnectedOpenGroupImage.affine_surjective (T.map (L.identityResidualMapToIdentity D m hm)))

/-- Whole triangle yields quotient-to-H0 scheme surjectivity. -/
theorem identityRightInvariantResidualIdentityFactor_surjective :
    Surjective (L.identityRightInvariantResidualIdentityFactor D m hm).left := by
  have he := congrArg (fun q => q.left) (L.identityRightInvariantResidualIdentityFactor_source D m hm)
  haveI : Surjective ((L.identityRightInvariantProjection D m hm).left ≫
      (L.identityRightInvariantResidualIdentityFactor D m hm).left) := by
    change (L.identityRightInvariantProjection D m hm).left ≫
      (L.identityRightInvariantResidualIdentityFactor D m hm).left =
      (L.identityResidualMapToIdentity D m hm).left at he
    rw [he]
    exact L.identityResidualMapToIdentity_surjective D m hm
  exact Surjective.of_comp (L.identityRightInvariantProjection D m hm).left
    (L.identityRightInvariantResidualIdentityFactor D m hm).left

/-- All quotient scalar maps are flat by the retained dense-group
flat-open theorem and the reduced target. -/
theorem identityRightInvariantResidualIdentityFactor_field_flat [IsAlgClosed K] :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantResidualIdentityFactor D m hm)).left := by
  letI := L.residualIdentity_reduced D
  letI := AffineReducedField.field_reduced (L.residualIdentityObject D) K
  letI : Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantResidualIdentityFactor D m hm)).left :=
    MorphismProperty.overPullbackMap (P := @Surjective) _ _
      (L.identityRightInvariantResidualIdentityFactor_surjective D m hm)
  exact ConnectedOpenGroupImage.affine_flat _

/-- Faithful scalar descent reflects the whole closure flatness back to the
same quotient factor. -/
theorem identityRightInvariantResidualIdentityFactor_flat :
    Flat (L.identityRightInvariantResidualIdentityFactor D m hm).left := by
  exact (AffineFieldFlat.scalar_flat_iff _ (AlgebraicClosure κ)).mp
    ((AffineFieldFlat.field_flat_iff_coordinate _ (AlgebraicClosure κ)).mp
      (L.identityRightInvariantResidualIdentityFactor_field_flat D m hm (AlgebraicClosure κ)))

/-- Source restriction is faithfully flat on entire coordinates. -/
theorem identityResidualMapToIdentity_faithfullyFlat :
    (L.identityResidualMapToIdentity D m hm).left.appTop.hom.FaithfullyFlat := by
  letI := L.identityResidualMapToIdentity_surjective D m hm
  exact (AffineFieldFlat.faithfullyFlat_iff_flat _).mpr (L.identityResidualMapToIdentity_flat D m hm)

/-- Same quotient-to-H0 factor is faithfully flat on entire coordinates. -/
theorem identityRightInvariantResidualIdentityFactor_faithfullyFlat :
    (L.identityRightInvariantResidualIdentityFactor D m hm).left.appTop.hom.FaithfullyFlat := by
  letI := L.identityRightInvariantResidualIdentityFactor_surjective D m hm
  exact (AffineFieldFlat.faithfullyFlat_iff_flat _).mpr (L.identityRightInvariantResidualIdentityFactor_flat D m hm)


/-- The same quotient-to-H0 map is finitely presented over the target. -/
theorem identityRightInvariantResidualIdentityFactor_finitePresentation :
    LocallyOfFinitePresentation (L.identityRightInvariantResidualIdentityFactor D m hm).left :=
  AffineGroupFlatNeighborhood.map_finitePresentation _

/-- Every field extension retains both maps and their Flat/surjective
scheme geometry. No algebraic/finite/closed receiving-field restriction. -/
theorem residualIdentityMaps_field_flat_surjective :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (Flat (T.map (L.identityResidualMapToIdentity D m hm)).left ∧
      Surjective (T.map (L.identityResidualMapToIdentity D m hm)).left) ∧
    (Flat (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left ∧
      Surjective (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left) := by
  exact ⟨⟨MorphismProperty.overPullbackMap (P := @Flat) _ _ (L.identityResidualMapToIdentity_flat D m hm),
      MorphismProperty.overPullbackMap (P := @Surjective) _ _ (L.identityResidualMapToIdentity_surjective D m hm)⟩,
    MorphismProperty.overPullbackMap (P := @Flat) _ _ (L.identityRightInvariantResidualIdentityFactor_flat D m hm),
    MorphismProperty.overPullbackMap (P := @Surjective) _ _ (L.identityRightInvariantResidualIdentityFactor_surjective D m hm)⟩

/-- Entire scalar global-coordinate maps of both factors are FF. -/
theorem residualIdentityMaps_field_coordinates_faithfullyFlat :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (T.map (L.identityResidualMapToIdentity D m hm)).left.appTop.hom.FaithfullyFlat ∧
      (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left.appTop.hom.FaithfullyFlat := by
  obtain ⟨⟨hG,hGS⟩,hQ,hQS⟩ := L.residualIdentityMaps_field_flat_surjective D m hm K
  letI := L.identityFlatFieldGAffine D m hm K
  exact ⟨(Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hG,hGS⟩,
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hQ,hQS⟩⟩

/-- Every field pullback retains the entire pi/group triangle. -/
theorem residualIdentityMaps_field_source_triangle :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    T.map (L.identityRightInvariantProjection D m hm) ≫
      T.map (L.identityRightInvariantResidualIdentityFactor D m hm) =
        T.map (L.identityResidualMapToIdentity D m hm) := by
  dsimp only
  rw [← Functor.map_comp,L.identityRightInvariantResidualIdentityFactor_source]

/-- Both H0 maps are fppf covers: Flat, surjective and LFP. -/
theorem residualIdentityMaps_fppf :
    (Flat (L.identityResidualMapToIdentity D m hm).left ∧
      Surjective (L.identityResidualMapToIdentity D m hm).left ∧
      LocallyOfFinitePresentation (L.identityResidualMapToIdentity D m hm).left) ∧
    (Flat (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
      Surjective (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
      LocallyOfFinitePresentation (L.identityRightInvariantResidualIdentityFactor D m hm).left) :=
  ⟨⟨L.identityResidualMapToIdentity_flat D m hm,L.identityResidualMapToIdentity_surjective D m hm,
      L.identityResidualMapToIdentity_finitePresentation D m hm⟩,
    L.identityRightInvariantResidualIdentityFactor_flat D m hm,
    L.identityRightInvariantResidualIdentityFactor_surjective D m hm,
    L.identityRightInvariantResidualIdentityFactor_finitePresentation D m hm⟩

end LocalDensityMass.BasedLattice
