import LocalDensityMass.Foundations.FlatDescent.FiniteFaithfulTensorDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFiniteness
import LocalDensityMass.Geometry.Residual.ResidualIdentityFlatness

/-! Same Q=Spec(B)-to-H0 is finite and faithfully flat.
The whole kernel and both kernel-pair projections are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance identityFiniteQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance identityFiniteHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance identityFiniteKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance identityFiniteQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance identityFiniteHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance identityFiniteHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance identityFiniteQHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm

/-- The same whole kernel constructs the quotient kernel pair;
this is a scheme isomorphism and does not assert a group product splitting. -/
def residualQuotientKernelPairIso :
    L.identityRightInvariantObject D m hm ⊗ L.quotientResidualIdentityKernelObject D m hm ≅
      pullback (L.identityRightInvariantResidualIdentityFactor D m hm)
        (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  GroupKernelPair.iso (L.identityRightInvariantResidualIdentityFactor D m hm)

theorem residualQuotientKernelPairIso_fst :
    (L.residualQuotientKernelPairIso D m hm).hom ≫ pullback.fst
      (L.identityRightInvariantResidualIdentityFactor D m hm)
      (L.identityRightInvariantResidualIdentityFactor D m hm) = fst _ _ :=
  GroupKernelPair.toPair_fst _
theorem residualQuotientKernelPairIso_snd :
    (L.residualQuotientKernelPairIso D m hm).hom ≫ pullback.snd
      (L.identityRightInvariantResidualIdentityFactor D m hm)
      (L.identityRightInvariantResidualIdentityFactor D m hm) =
    fst _ _ * (snd _ _ ≫ L.quotientResidualIdentityKernelInclusion D m hm) :=
  GroupKernelPair.toPair_snd _

/-- The underlying scheme iso retains the two projections. -/
def residualQuotientKernelPairSchemeIso :=
  (Over.forget _).mapIso (L.residualQuotientKernelPairIso D m hm)

/-- True base change of finite whole K and the pair iso make the
first kernel-pair projection finite before descending q itself. -/
theorem residualQuotientKernelPair_fst_finite :
    IsFinite (pullback.fst (L.identityRightInvariantResidualIdentityFactor D m hm)
      (L.identityRightInvariantResidualIdentityFactor D m hm)).left :=
  FiniteFaithfulTensor.kernelPair_fst_finite _ (L.quotientResidualIdentityKernel_finite D m hm)

/-- Same quotient factor is FINITE, from its whole kernel
and entire faithfully flat coordinates, supplied internally. -/
theorem identityRightInvariantResidualIdentityFactor_finite :
    IsFinite (L.identityRightInvariantResidualIdentityFactor D m hm).left :=
  FiniteFaithfulTensor.group_map_finite _
    (L.identityRightInvariantResidualIdentityFactor_faithfullyFlat D m hm)
    (L.quotientResidualIdentityKernel_finite D m hm)

/-- The entire coordinate homomorphism is finite over the H0 coordinate ring. No scalar or reduction of the map is substituted. -/
theorem identityRightInvariantResidualIdentityFactor_coordinates_finite :
    (L.identityRightInvariantResidualIdentityFactor D m hm).left.appTop.hom.Finite := by
  letI := L.identityRightInvariantResidualIdentityFactor_finite D m hm
  exact (L.identityRightInvariantResidualIdentityFactor D m hm).left.finite_app ⊤ (isAffineOpen_top _)

/-- Both whole triangles remain attached to the finite map. -/
theorem residualQuotient_finite_source_triangles :
    IsFinite (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    L.identityRightInvariantProjection D m hm ≫ L.identityRightInvariantResidualIdentityFactor D m hm =
      L.identityResidualMapToIdentity D m hm ∧
    L.identityRightInvariantResidualIdentityFactor D m hm ≫ L.residualIdentityInclusion D =
      L.identityRightInvariantResidualFactor D m hm :=
  ⟨L.identityRightInvariantResidualIdentityFactor_finite D m hm,
    L.identityRightInvariantResidualIdentityFactor_source D m hm,
    L.identityRightInvariantResidualIdentityFactor_triangle D m hm⟩

/-- Same group factor is finite and a fppf cover. -/
theorem residualQuotient_finite_fppf :
    IsFinite (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    Flat (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    Surjective (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    LocallyOfFinitePresentation (L.identityRightInvariantResidualIdentityFactor D m hm).left :=
  ⟨L.identityRightInvariantResidualIdentityFactor_finite D m hm,
    L.identityRightInvariantResidualIdentityFactor_flat D m hm,
    L.identityRightInvariantResidualIdentityFactor_surjective D m hm,
    L.identityRightInvariantResidualIdentityFactor_finitePresentation D m hm⟩

/-- Every receiving-field map remains finite with its entire finite
and faithfully flat coordinate homomorphism. No field-degree restrictions. -/
theorem residualQuotient_field_finite_coordinates (E : Type u) [Field E] [Algebra κ E] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
    IsFinite (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left ∧
      (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left.appTop.hom.Finite ∧
      (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left.appTop.hom.FaithfullyFlat := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
  letI : IsAffine (T.obj (L.residualIdentityObject D)).left :=
    (GeometricComponentModel.field_geometry (K := E) (L.residualIdentityObject D)).1
  letI : IsFinite (T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left :=
    MorphismProperty.overPullbackMap (P := @IsFinite) _ _ (L.identityRightInvariantResidualIdentityFactor_finite D m hm)
  exact ⟨inferInstance,(T.map (L.identityRightInvariantResidualIdentityFactor D m hm)).left.finite_app ⊤
    (isAffineOpen_top _),(L.residualIdentityMaps_field_coordinates_faithfullyFlat D m hm E).2⟩

end LocalDensityMass.BasedLattice
