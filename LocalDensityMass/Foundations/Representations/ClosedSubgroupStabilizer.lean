import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import LocalDensityMass.Foundations.Representations.FiniteSubgroupScalarStabilizer
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType

/-! Whole defining-ideal and finite scalar-subspace stabilizers for a closed subgroup of an arbitrary affine group of finite type. No lattice
model, invariant vector or whole invariant-kernel equality is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ]
variable {G H : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [GrpObj H] [IsAffine H.left]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jSub : H ⟶ G) [IsMonHom jSub] [IsClosedImmersion jSub.left]

local instance subgroupSepGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance subgroupSepNGroup : GrpObj (H) := (inferInstance : GrpObj H)
local instance subgroupSepGAffine : IsAffine (G).left := inferInstance
local instance subgroupSepNAffine : IsAffine (H).left := (inferInstance : IsAffine H.left)
local instance subgroupSepClosed : IsClosedImmersion (jSub).left := (inferInstance : IsClosedImmersion jSub.left)
local instance subgroupSepHom : IsMonHom (jSub) := (inferInstance : IsMonHom jSub)
local instance subgroupSepRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) := AffineFieldFlat.coordinateGroup _
local instance subgroupSepSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (H))) := AffineFieldFlat.coordinateGroup _
theorem subgroupSepRFinite : Algebra.FiniteType κ (NaiveOrthogonal.globalRing (G)) := by
  letI := (inferInstance : LocallyOfFiniteType G.hom)
  exact ComponentAffine.globalFiniteType _

/-- Entire closed subgroup Gamma coordinates. -/
def definingCoordinates : NaiveOrthogonal.globalRing (G) →ₐ[κ]
    NaiveOrthogonal.globalRing (H) :=
  NaiveOrthogonal.globalPullback (jSub)
local instance subgroupSepCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (definingCoordinates (jSub := jSub))) :=
  AffineFieldFlat.coordinate_isMonHom _

theorem definingCoordinates_surjective : Function.Surjective (definingCoordinates (jSub := jSub)) :=
  AffineClosedSubgroupCoordinates.surjective _

/-- Full defining ideal; no radical or pointwise replacement. -/
def definingIdeal : Ideal (NaiveOrthogonal.globalRing (G)) :=
  FiniteSubgroupStabilizer.ideal (definingCoordinates (jSub := jSub))
def definingGenerators : Finset (NaiveOrthogonal.globalRing (G)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.generators (definingCoordinates (jSub := jSub))
theorem definingGenerators_span : Ideal.span (definingGenerators (jSub := jSub) : Set _) =
    definingIdeal (jSub := jSub) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.generators_span _

/-- Finite subcomodule contains all ideal generators. -/
def finiteCoordinateCarrier : Submodule κ (NaiveOrthogonal.globalRing (G)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.carrier (definingCoordinates (jSub := jSub))
local instance subgroupSepCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.carrierFinite _
theorem definingGenerators_mem_carrier (r : NaiveOrthogonal.globalRing (G))
    (hr : r ∈ definingGenerators (jSub := jSub)) : r ∈ finiteCoordinateCarrier (jSub := jSub) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.generator_mem_carrier _ r hr

/-- Intersection with the entire defining ideal in same finite carrier. -/
def finiteIdealSpace : Submodule κ (finiteCoordinateCarrier (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.idealSpace (definingCoordinates (jSub := jSub))
local instance subgroupSepIdealSpaceFinite : Module.Finite κ (finiteIdealSpace (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.idealSpaceFinite _
def finiteCoordinateCoaction : finiteCoordinateCarrier (jSub := jSub) →ₗ[κ]
    finiteCoordinateCarrier (jSub := jSub) ⊗[κ] NaiveOrthogonal.globalRing (G) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.coaction (definingCoordinates (jSub := jSub))
theorem finiteCoordinateCoaction_spec (v : finiteCoordinateCarrier (jSub := jSub)) :
    TensorProduct.map (finiteCoordinateCarrier (jSub := jSub)).subtype LinearMap.id
      (finiteCoordinateCoaction (jSub := jSub) v) =
      AffineEtaleReduction.comultiplication (A := κ)
        (NaiveOrthogonal.globalRing (G)) v.val := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.coaction_spec _ v

/-- Exact finite ideal-subspace equations detect a unique given subgroup lift
on every scheme test. No test Gamma geometry or supplied factor is used. -/
theorem finiteStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ w : finiteIdealSpace (jSub := jSub),
      FiniteSubgroupStabilizer.translated (definingCoordinates (jSub := jSub))
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
          (p ≫ (ComponentAffine.globalIso (G)).hom)) w.val.val = 0) ↔
    ∃! q : X ⟶ H,
      q ≫ jSub = p := by
  letI := subgroupSepRFinite (G := G)
  exact (FiniteSubgroupStabilizer.finite_stabilizer_iff (definingCoordinates (jSub := jSub))
    (definingCoordinates_surjective (jSub := jSub)) _).trans
    (AffineClosedSubgroupCoordinates.point_factor_iff (jSub) X p)
/-- Scalar inclusion of the same finite ideal space for every algebra. -/
def finiteScalarInclusion (T : Type u) [CommRing T] [Algebra κ T] :
    T ⊗[κ] finiteIdealSpace (jSub := jSub) →ₗ[T] T ⊗[κ] finiteCoordinateCarrier (jSub := jSub) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.scalarInclusion (definingCoordinates (jSub := jSub)) T

/-- Entire right-translation operator from the same constructed finite coaction. -/
def finiteTranslationOperator (T : Type u) [CommRing T] [Algebra κ T]
    (f : NaiveOrthogonal.globalRing (G) →ₐ[κ] T) :
    Module.End T (T ⊗[κ] finiteCoordinateCarrier (jSub := jSub)) := by
  letI := subgroupSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.operator (definingCoordinates (jSub := jSub)) T f

/-- The whole scalar-extended finite-subspace stabilizer is EXACTLY the image
of given subgroup on every scheme test, with unique lifts. -/
theorem finiteScalarStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] finiteIdealSpace (jSub := jSub),
      finiteTranslationOperator (jSub := jSub) (NaiveOrthogonal.globalRing X)
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
          (p ≫ (ComponentAffine.globalIso (G)).hom))
        (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (finiteScalarInclusion (jSub := jSub) (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ H,
      q ≫ jSub = p := by
  letI := subgroupSepRFinite (G := G)
  exact (FiniteSubgroupStabilizer.scalar_stabilizer_iff (definingCoordinates (jSub := jSub))
    (NaiveOrthogonal.globalRing X) (definingCoordinates_surjective (jSub := jSub)) _).trans
    (AffineClosedSubgroupCoordinates.point_factor_iff (jSub) X p)
end LocalDensityMass.ClosedSubgroup
