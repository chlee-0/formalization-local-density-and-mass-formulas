import LocalDensityMass.Foundations.Representations.ClosedSubgroupStabilizer
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import LocalDensityMass.Foundations.Representations.FiniteSubgroupScalarStabilizer
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme

/-! Whole defining-ideal and finite scalar-subspace stabilizers for a closed Ga subgroup of an arbitrary affine group of finite type. No lattice
model, invariant vector or whole invariant-kernel equality is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericStabilizerGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]

local instance gaSepGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance gaSepNGroup : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance gaSepGAffine : IsAffine (G).left := inferInstance
local instance gaSepNAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
local instance gaSepClosed : IsClosedImmersion (jGa).left := (inferInstance : IsClosedImmersion jGa.left)
local instance gaSepHom : IsMonHom (jGa) := (inferInstance : IsMonHom jGa)
local instance gaSepRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) := AffineFieldFlat.coordinateGroup _
local instance gaSepSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (AdditiveGroupScheme.object κ))) := AffineFieldFlat.coordinateGroup _
theorem gaSepRFinite : Algebra.FiniteType κ (NaiveOrthogonal.globalRing (G)) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.subgroupSepRFinite (G := G)

/-- Entire closed subgroup Gamma coordinates. -/
def definingCoordinates : NaiveOrthogonal.globalRing (G) →ₐ[κ]
    NaiveOrthogonal.globalRing (AdditiveGroupScheme.object κ) :=
  NaiveOrthogonal.globalPullback (jGa)
local instance gaSepCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (definingCoordinates (jGa := jGa))) :=
  AffineFieldFlat.coordinate_isMonHom _

theorem definingCoordinates_surjective : Function.Surjective (definingCoordinates (jGa := jGa)) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.definingCoordinates_surjective (jSub := jGa)

/-- Full defining ideal; no radical or pointwise replacement. -/
def definingIdeal : Ideal (NaiveOrthogonal.globalRing (G)) :=
  FiniteSubgroupStabilizer.ideal (definingCoordinates (jGa := jGa))
def definingGenerators : Finset (NaiveOrthogonal.globalRing (G)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.generators (definingCoordinates (jGa := jGa))
theorem definingGenerators_span : Ideal.span (definingGenerators (jGa := jGa) : Set _) =
    definingIdeal (jGa := jGa) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.definingGenerators_span (jSub := jGa)

/-- Finite subcomodule contains all ideal generators. -/
def finiteCoordinateCarrier : Submodule κ (NaiveOrthogonal.globalRing (G)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.carrier (definingCoordinates (jGa := jGa))
local instance gaSepCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.carrierFinite _
theorem definingGenerators_mem_carrier (r : NaiveOrthogonal.globalRing (G))
    (hr : r ∈ definingGenerators (jGa := jGa)) : r ∈ finiteCoordinateCarrier (jGa := jGa) := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.definingGenerators_mem_carrier (jSub := jGa) r hr

/-- Intersection with the entire defining ideal in same finite carrier. -/
def finiteIdealSpace : Submodule κ (finiteCoordinateCarrier (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.idealSpace (definingCoordinates (jGa := jGa))
local instance gaSepIdealSpaceFinite : Module.Finite κ (finiteIdealSpace (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.idealSpaceFinite _
def finiteCoordinateCoaction : finiteCoordinateCarrier (jGa := jGa) →ₗ[κ]
    finiteCoordinateCarrier (jGa := jGa) ⊗[κ] NaiveOrthogonal.globalRing (G) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.coaction (definingCoordinates (jGa := jGa))
theorem finiteCoordinateCoaction_spec (v : finiteCoordinateCarrier (jGa := jGa)) :
    TensorProduct.map (finiteCoordinateCarrier (jGa := jGa)).subtype LinearMap.id
      (finiteCoordinateCoaction (jGa := jGa) v) =
      AffineEtaleReduction.comultiplication (A := κ)
        (NaiveOrthogonal.globalRing (G)) v.val := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteCoordinateCoaction_spec (jSub := jGa) v

/-- Exact finite ideal-subspace equations detect a unique given Ga lift
on every scheme test. No test Gamma geometry or supplied factor is used. -/
theorem finiteStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ w : finiteIdealSpace (jGa := jGa),
      FiniteSubgroupStabilizer.translated (definingCoordinates (jGa := jGa))
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
          (p ≫ (ComponentAffine.globalIso (G)).hom)) w.val.val = 0) ↔
    ∃! q : X ⟶ AdditiveGroupScheme.object κ,
      q ≫ jGa = p := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteStabilizer_allScheme (jSub := jGa) X p

/-- Scalar inclusion of the same finite ideal space for every algebra. -/
def finiteScalarInclusion (T : Type u) [CommRing T] [Algebra κ T] :
    T ⊗[κ] finiteIdealSpace (jGa := jGa) →ₗ[T] T ⊗[κ] finiteCoordinateCarrier (jGa := jGa) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.scalarInclusion (definingCoordinates (jGa := jGa)) T

/-- Entire right-translation operator from the same constructed finite coaction. -/
def finiteTranslationOperator (T : Type u) [CommRing T] [Algebra κ T]
    (f : NaiveOrthogonal.globalRing (G) →ₐ[κ] T) :
    Module.End T (T ⊗[κ] finiteCoordinateCarrier (jGa := jGa)) := by
  letI := gaSepRFinite (G := G)
  exact FiniteSubgroupStabilizer.operator (definingCoordinates (jGa := jGa)) T f

/-- The whole scalar-extended finite-subspace stabilizer is EXACTLY the image
of given Ga on every scheme test, with unique lifts. -/
theorem finiteScalarStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] finiteIdealSpace (jGa := jGa),
      finiteTranslationOperator (jGa := jGa) (NaiveOrthogonal.globalRing X)
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (G)) X
          (p ≫ (ComponentAffine.globalIso (G)).hom))
        (finiteScalarInclusion (jGa := jGa) (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (finiteScalarInclusion (jGa := jGa) (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ AdditiveGroupScheme.object κ,
      q ≫ jGa = p := by
  letI : CharP κ 2 := inferInstance
  exact ClosedSubgroup.finiteScalarStabilizer_allScheme (jSub := jGa) X p

end LocalDensityMass.ClosedGa
