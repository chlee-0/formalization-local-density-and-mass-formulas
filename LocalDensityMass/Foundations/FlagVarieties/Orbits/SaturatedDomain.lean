import LocalDensityMass.Foundations.FlatDescent.ProjectiveScalarGeometry
import LocalDensityMass.Foundations.GroupSchemes.ReducedOrbitClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.SymmetricActionGrading
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedOrbit
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Derived smooth/reduced geometry of the same scalar-product source
and whole factorization of its honest saturated orbit into its closure. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance saturatedSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts

local instance saturatedSourceQSmooth : Smooth (L.identityRightInvariantObject D m hm).hom :=
  L.identityRightInvariantObject_smooth D m hm
local instance saturatedSourceFieldQSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := by
  change Smooth (pullback.snd _ _)
  infer_instance

theorem quotientFieldBorelSaturatedSource_smooth : Smooth (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom :=
  saturatedSource_smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))

theorem quotientFieldBorelSaturatedSource_reduced : IsReduced (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  saturatedSource_reduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))

variable [IsAlgClosed K]
local instance saturatedSourceGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local instance saturatedSourceProductReduced : IsReduced (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  L.quotientFieldBorelSaturatedSource_reduced D m hm K
open ReducedOrbitClosure

/-- Reducedness of the product source identifies the whole orbit kernel. -/
theorem quotientFieldBorelSaturatedConeOrbit_ker :
    (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left.ker =
      ReducedOrbitClosure.ideal (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left :=
  ker_eq_vanishingIdeal _

def quotientFieldBorelSaturatedConeOrbitClosure := object (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

def quotientFieldBorelSaturatedConeOrbitClosureInclusion := inclusion (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

def quotientFieldBorelSaturatedConeOrbitClosureFactor := factor (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

theorem quotientFieldBorelSaturatedConeOrbitClosure_range :
    Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K) = closure (Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left) := inclusion_range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

theorem quotientFieldBorelSaturatedConeOrbitClosure_triangle :
    L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K ≫ L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K = (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := factor_inclusion (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

theorem quotientFieldBorelSaturatedConeOrbitClosure_on_tests {T : Scheme.{u}} (p : T ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left) :
    (p ≫ L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K) ≫ L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K = p ≫ (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := factor_on_tests (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left p

theorem quotientFieldBorelSaturatedConeOrbitClosure_reduced : IsReduced (L.quotientFieldBorelSaturatedConeOrbitClosure D m hm K) :=
  object_reduced (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

theorem quotientFieldBorelSaturatedConeOrbitClosureInclusion_closed : IsClosedImmersion (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K) :=
  inclusion_closed (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left

theorem quotientFieldBorelSaturatedConeOrbitClosureFactor_unique
    (q : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left ⟶ L.quotientFieldBorelSaturatedConeOrbitClosure D m hm K)
    (hq : q ≫ L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K = (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left) : q = L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K := factor_unique (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left q hq

/-- The saturated closure retains the Spec K base. -/
def quotientFieldBorelSaturatedConeOrbitClosureOver : Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K ≫ (L.quotientFieldBorelCone D m hm K).hom)

def quotientFieldBorelSaturatedConeOrbitClosureFactorOver :
    (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⟶ L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K :=
  Over.homMk (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K) (by
    change L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K ≫
      (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K ≫ _) = _
    rw [← Category.assoc,L.quotientFieldBorelSaturatedConeOrbitClosure_triangle]
    exact (L.quotientFieldBorelSaturatedConeOrbit D m hm K).w)

def quotientFieldBorelSaturatedConeOrbitClosureInclusionOver :
    L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K ⟶ L.quotientFieldBorelCone D m hm K :=
  Over.homMk (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K) rfl

theorem quotientFieldBorelSaturatedConeOrbitClosure_over_triangle :
    L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K ≫
      L.quotientFieldBorelSaturatedConeOrbitClosureInclusionOver D m hm K = (L.quotientFieldBorelSaturatedConeOrbit D m hm K) := by
  apply Over.OverMorphism.ext
  exact L.quotientFieldBorelSaturatedConeOrbitClosure_triangle D m hm K
/-- The saturated closure has its affine finite-type geometry. -/
theorem quotientFieldBorelSaturatedConeOrbitClosure_geometry :
    IsAffine (L.quotientFieldBorelSaturatedConeOrbitClosure D m hm K) ∧
      LocallyOfFiniteType (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).hom := by
  letI : IsAffine (L.quotientFieldBorelCone D m hm K).left := by
    change IsAffine (Spec (.of (SymmetricAlgebra K (Module.Dual K _))))
    infer_instance
  letI : LocallyOfFiniteType (L.quotientFieldBorelCone D m hm K).hom :=
    symmetricCone_finiteType (L.quotientFieldBorelLineBasis D m hm K)
  constructor
  · change IsAffine (ReducedOrbitClosure.object (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left)
    exact isAffine_of_isAffineHom (ReducedOrbitClosure.inclusion (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left)
  · letI : LocallyOfFiniteType (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K) := by
      change LocallyOfFiniteType (ReducedOrbitClosure.inclusion (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left)
      infer_instance
    change LocallyOfFiniteType (L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K ≫ _)
    infer_instance

/-- Constructibility in the closure, with no orbit-openness premise. -/
theorem quotientFieldBorelSaturatedConeOrbitClosureFactor_constructible :
    IsConstructible (Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K)) := by
  letI := (saturatedSource_geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm))).1
  letI := (saturatedSource_geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm))).2
  letI : IsAffine (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).left :=
    (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).1
  letI := (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).2
  exact AffineGroupFlatNeighborhood.image_constructible
    (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K)

/-- The whole factor has dense ALL-point range in precisely this saturated closure. -/
theorem quotientFieldBorelSaturatedConeOrbitClosureFactor_dense :
    DenseRange (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K) := by
  let j := L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K
  let f := L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K
  letI : IsClosedImmersion j := L.quotientFieldBorelSaturatedConeOrbitClosureInclusion_closed D m hm K
  have h : j '' Set.range f = Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := by
    rw [← Set.range_comp]
    change Set.range (f ≫ j) = _
    rw [L.quotientFieldBorelSaturatedConeOrbitClosure_triangle]
  rw [denseRange_iff_closure_range,j.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,h,
    ← L.quotientFieldBorelSaturatedConeOrbitClosure_range]
  exact Set.eq_univ_of_forall (fun x => ⟨x,rfl⟩)
end LocalDensityMass.BasedLattice
