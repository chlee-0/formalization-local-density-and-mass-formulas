import LocalDensityMass.Foundations.FiniteGroups.FiniteConnectedGroupUnit
import LocalDensityMass.Geometry.Residual.GeometricReductivity
import LocalDensityMass.Geometry.Residual.ResidualIdentityFiniteness

/-! Same Q is geometrically reductive. Closure-only normal
unipotent tests map trivially to H0, lift into the whole finite q-kernel, and
are finite smooth connected groups. No quotient-reductivity certificate. -/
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
local instance quotientReductiveSourceRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance quotientReductiveSourceAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance quotientReductiveQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance quotientReductiveHGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance quotientReductiveQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance quotientReductiveQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
local instance quotientReductiveHAffine : IsAffine (L.residualIdentityObject D).left :=
  (L.residualIdentity_geometry D).1
local instance quotientReductiveHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom :=
  (L.residualIdentity_geometry D).2
local instance quotientReductiveqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm

variable (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
local instance quotientReductiveFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance quotientReductiveFieldHGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) := Functor.grpObjObj
local instance quotientReductiveFieldqHom : IsMonHom
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance
local instance quotientReductiveFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) (L.identityRightInvariantObject D m hm)).1
local instance quotientReductiveFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) (L.identityRightInvariantObject D m hm)).2
local instance quotientReductiveFieldHAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)).left :=
  (GeometricComponentModel.field_geometry (K := K) (L.residualIdentityObject D)).1
local instance quotientReductiveFieldqFinite : IsFinite
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantResidualIdentityFactor D m hm)).left :=
  (L.residualQuotient_field_finite_coordinates D m hm K).1

omit [Algebra.IsAlgebraic κ K] in
/-- Finite FF q lifts closed-field points on the fibres.
This asserts no arbitrary-test point-surjectivity. -/
theorem quotientResidualField_points_surjective : Function.Surjective
    (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.identityRightInvariantResidualIdentityFactor D m hm))
      (AffineEtaleReduction.affine (A := K) K)) := by
  letI := (L.residualIdentityMaps_field_flat_surjective D m hm K).2.2
  exact AffineGeometricFinite.closed_field_points_surjective _

variable (M : SchemeLinear.NormalUnipotentSubgroup
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm)))

omit [Algebra.IsAlgebraic κ K] in
/-- Receiving-field q point lifts transport the normal image of M
into the H0 fibre, without a separately postulated image subgroup. -/
theorem quotientGeometricNormalUnipotent_residual_normal :
    (GroupSchemeKernel.pointHom
      (M.inclusion ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.identityRightInvariantResidualIdentityFactor D m hm))
      (AffineEtaleReduction.affine (A := K) K)).range.Normal := by
  let X := AffineEtaleReduction.affine (A := K) K
  let q := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
    (L.identityRightInvariantResidualIdentityFactor D m hm)
  have he : GroupSchemeKernel.pointHom (M.inclusion ≫ q) X =
      (GroupSchemeKernel.pointHom q X).comp (GroupSchemeKernel.pointHom M.inclusion X) := by
    ext p
    exact (Category.assoc _ _ _).symm
  rw [he,MonoidHom.range_comp]
  exact Subgroup.Normal.map (M.normal X) _
    (L.quotientResidualField_points_surjective D m hm K)

/-- Geometric H0 exclusion applies DIRECTLY to the M, defined only
over K if necessary, and kills its entire q composite. -/
theorem quotientGeometricNormalUnipotent_residual_eq_one :
    M.inclusion ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantResidualIdentityFactor D m hm) = 1 :=
  L.residualIdentity_geometric_smooth_unipotent_normal_eq_one D (K := K) M.object M.unipotent _
    (L.quotientGeometricNormalUnipotent_residual_normal D m hm K M)

/-- The whole kernel lift is closed and finite. The q finiteness
supplies every input internally, without reducing the kernel. -/
theorem quotientGeometricNormalUnipotent_finite : IsFinite M.object.hom :=
  GroupSchemeKernel.closed_source_finite _ M.inclusion
    (L.quotientGeometricNormalUnipotent_residual_eq_one D m hm K M)

/-- Finite/Smooth/connected geometry gives a whole unit scheme iso. -/
def quotientGeometricNormalUnipotentUnitIso :
    M.object ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) := by
  letI := L.quotientGeometricNormalUnipotent_finite D m hm K M
  exact FiniteConnectedGroup.unitIso M.object

/-- Every closure-only normal unipotent subgroup inclusion is the
whole trivial morphism of schemes into same Q_K. -/
theorem quotientGeometricNormalUnipotent_eq_one : M.inclusion = 1 := by
  letI := L.quotientGeometricNormalUnipotent_finite D m hm K M
  exact FiniteConnectedGroup.group_map_eq_one M.object M.inclusion

/-- Whole triviality on every receiving-field scheme, including nonaffine
and nonreduced tests. No geometry premise on that test. -/
theorem quotientGeometricNormalUnipotent_allScheme
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ M.object) : p ≫ M.inclusion = 1 := by
  rw [L.quotientGeometricNormalUnipotent_eq_one D m hm K M,MonObj.comp_one]

/-- Same Q geometric unit subgroup has the radical
maximum unique group factorization property, without any radical certificate. -/
theorem identityRightInvariant_geometric_unit_radical :
    SchemeLinear.IsUnipotentRadical (SchemeLinear.unitNormalUnipotentSubgroup
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.identityRightInvariantObject D m hm))) := by
  apply SchemeLinear.unit_isUnipotentRadical_of_exclusion
  intro M
  exact L.quotientGeometricNormalUnipotent_eq_one D m hm (AlgebraicClosure κ) M

/-- Pi is truly surjective after base change, so same Q has connected closure fibre from the Gtilde0 connected fibre. -/
theorem identityRightInvariant_geometric_fibre_connected : ConnectedSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.identityRightInvariantObject D m hm)).left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let T := Over.pullback b
  let i := LeftTensorGroup.iso (k := κ) (L.identityKernelRing D m) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m)).left :=
    L.identityKernel_geometricallyConnected D m
  letI : ConnectedSpace (T.obj (L.identityKernelObject D m)).left :=
    i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous
  letI := (L.identityRightInvariantFieldProjection_flat_surjective D m hm (AlgebraicClosure κ)).2
  exact (T.map (L.identityRightInvariantProjection D m hm)).left.surjective.connectedSpace
    (T.map (L.identityRightInvariantProjection D m hm)).left.continuous

/-- The invariant quotient Q is geometrically
reductive, with geometry and its true geometric unit radical. -/
theorem identityRightInvariant_reductive :
    SchemeLinear.IsReductive (L.identityRightInvariantObject D m hm) where
  affine := (L.identityRightInvariantObject_geometry D m hm).1
  finite_type := (L.identityRightInvariantObject_geometry D m hm).2
  smooth := L.identityRightInvariantObject_smooth D m hm
  connected := L.identityRightInvariantObject_connected D m hm
  geometric_connected := L.identityRightInvariant_geometric_fibre_connected D m hm
  geometric_unit_radical := L.identityRightInvariant_geometric_unit_radical D m hm

/-- The reductive quotient retains same finite faithfully flat q
and its entire fppf geometry, rather than an abstract replacement. -/
theorem residualQuotient_reductive_finite_fppf :
    SchemeLinear.IsReductive (L.identityRightInvariantObject D m hm) ∧
    IsFinite (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    Flat (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    Surjective (L.identityRightInvariantResidualIdentityFactor D m hm).left ∧
    LocallyOfFinitePresentation (L.identityRightInvariantResidualIdentityFactor D m hm).left :=
  ⟨L.identityRightInvariant_reductive D m hm,L.residualQuotient_finite_fppf D m hm⟩
end LocalDensityMass.BasedLattice
