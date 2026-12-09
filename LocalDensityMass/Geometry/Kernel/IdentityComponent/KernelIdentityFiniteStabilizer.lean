import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import LocalDensityMass.Foundations.Representations.FiniteSubgroupScalarStabilizer
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityNormality

/-! Finite coordinate/ideal spaces for same U⁰ in Gtilde⁰.
Their entire translated-ideal equations detect unique all-scheme U⁰
lifts. This does not identify Kpi with U⁰ or construct invariant vectors. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance sepGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance sepNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance sepGAffine : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec _))
local instance sepNAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left := inferInstanceAs (IsAffine (Spec _))
local instance sepClosed : IsClosedImmersion (L.reducedKernelIdentityToIdentity D m hm).left := L.reducedKernelIdentityToIdentity_closed D m hm
local instance sepHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) := L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance sepRGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.identityKernelObject D m))) := AffineFieldFlat.coordinateGroup _
local instance sepSGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) := AffineFieldFlat.coordinateGroup _
def sepRFinite : Algebra.FiniteType κ (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) := by
  letI := L.identityKernelProjection_smooth D m hm
  exact ComponentAffine.globalFiniteType _

/-- Entire closed subgroup Gamma coordinates. -/
def u0DefiningCoordinates : NaiveOrthogonal.globalRing (L.identityKernelObject D m) →ₐ[κ]
    NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm) :=
  NaiveOrthogonal.globalPullback (L.reducedKernelIdentityToIdentity D m hm)
local instance sepCoordinateHom : IsMonHom
    (AffineEtaleReduction.affineMap (L.u0DefiningCoordinates D m hm)) :=
  AffineFieldFlat.coordinate_isMonHom _

theorem u0DefiningCoordinates_surjective : Function.Surjective (L.u0DefiningCoordinates D m hm) :=
  AffineClosedSubgroupCoordinates.surjective _

/-- Full defining ideal; no radical or pointwise replacement. -/
def u0DefiningIdeal : Ideal (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) :=
  FiniteSubgroupStabilizer.ideal (L.u0DefiningCoordinates D m hm)
def u0DefiningGenerators : Finset (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.generators (L.u0DefiningCoordinates D m hm)
theorem u0DefiningGenerators_span : Ideal.span (L.u0DefiningGenerators D m hm : Set _) =
    L.u0DefiningIdeal D m hm := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.generators_span _

/-- Finite subcomodule contains all ideal generators. -/
def u0FiniteCoordinateCarrier : Submodule κ (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.carrier (L.u0DefiningCoordinates D m hm)
local instance sepCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.carrierFinite _
theorem u0DefiningGenerators_mem_carrier (r : NaiveOrthogonal.globalRing (L.identityKernelObject D m))
    (hr : r ∈ L.u0DefiningGenerators D m hm) : r ∈ L.u0FiniteCoordinateCarrier D m hm := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.generator_mem_carrier _ r hr

/-- Intersection with the entire defining ideal in same finite carrier. -/
def u0FiniteIdealSpace : Submodule κ (L.u0FiniteCoordinateCarrier D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.idealSpace (L.u0DefiningCoordinates D m hm)
local instance sepIdealSpaceFinite : Module.Finite κ (L.u0FiniteIdealSpace D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.idealSpaceFinite _
def u0FiniteCoordinateCoaction : L.u0FiniteCoordinateCarrier D m hm →ₗ[κ]
    L.u0FiniteCoordinateCarrier D m hm ⊗[κ] NaiveOrthogonal.globalRing (L.identityKernelObject D m) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.coaction (L.u0DefiningCoordinates D m hm)
theorem u0FiniteCoordinateCoaction_spec (v : L.u0FiniteCoordinateCarrier D m hm) :
    TensorProduct.map (L.u0FiniteCoordinateCarrier D m hm).subtype LinearMap.id
      (L.u0FiniteCoordinateCoaction D m hm v) =
      AffineEtaleReduction.comultiplication (A := κ)
        (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) v.val := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.coaction_spec _ v

/-- Exact finite ideal-subspace equations detect a unique U⁰ lift
on every scheme test. No test Gamma geometry or supplied factor is used. -/
theorem u0FiniteStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    (∀ w : L.u0FiniteIdealSpace D m hm,
      FiniteSubgroupStabilizer.translated (L.u0DefiningCoordinates D m hm)
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) X
          (p ≫ (ComponentAffine.globalIso (L.identityKernelObject D m)).hom)) w.val.val = 0) ↔
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  letI := L.sepRFinite D m hm
  exact (FiniteSubgroupStabilizer.finite_stabilizer_iff (L.u0DefiningCoordinates D m hm)
    (L.u0DefiningCoordinates_surjective D m hm) _).trans
    (AffineClosedSubgroupCoordinates.point_factor_iff (L.reducedKernelIdentityToIdentity D m hm) X p)
/-- Scalar inclusion of the same finite ideal space for every algebra. -/
def u0FiniteScalarInclusion (T : Type u) [CommRing T] [Algebra κ T] :
    T ⊗[κ] L.u0FiniteIdealSpace D m hm →ₗ[T] T ⊗[κ] L.u0FiniteCoordinateCarrier D m hm := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.scalarInclusion (L.u0DefiningCoordinates D m hm) T

/-- Entire right-translation operator from the same constructed finite coaction. -/
def u0FiniteTranslationOperator (T : Type u) [CommRing T] [Algebra κ T]
    (f : NaiveOrthogonal.globalRing (L.identityKernelObject D m) →ₐ[κ] T) :
    Module.End T (T ⊗[κ] L.u0FiniteCoordinateCarrier D m hm) := by
  letI := L.sepRFinite D m hm
  exact FiniteSubgroupStabilizer.operator (L.u0DefiningCoordinates D m hm) T f

/-- The whole scalar-extended finite-subspace stabilizer is EXACTLY the image
of U⁰ on every scheme test, with unique lifts. -/
theorem u0FiniteScalarStabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    (∀ z : NaiveOrthogonal.globalRing X ⊗[κ] L.u0FiniteIdealSpace D m hm,
      L.u0FiniteTranslationOperator D m hm (NaiveOrthogonal.globalRing X)
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) X
          (p ≫ (ComponentAffine.globalIso (L.identityKernelObject D m)).hom))
        (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X) z) ∈
      LinearMap.range (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X))) ↔
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  letI := L.sepRFinite D m hm
  exact (FiniteSubgroupStabilizer.scalar_stabilizer_iff (L.u0DefiningCoordinates D m hm)
    (NaiveOrthogonal.globalRing X) (L.u0DefiningCoordinates_surjective D m hm) _).trans
    (AffineClosedSubgroupCoordinates.point_factor_iff (L.reducedKernelIdentityToIdentity D m hm) X p)
end LocalDensityMass.BasedLattice
