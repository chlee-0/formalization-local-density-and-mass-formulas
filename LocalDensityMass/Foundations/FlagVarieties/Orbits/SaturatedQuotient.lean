import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedPair
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

/-! Categorical quotient by the same inverse-character right action.
Arbitrary target schemes over K, without a supplied descent certificate. -/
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
local instance saturatedQuotientCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedQuotientCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedQuotientCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedQuotientFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedQuotientFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedQuotientFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance saturatedQuotientGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

local instance saturatedQuotientProductAffine : IsAffine (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).1
local instance saturatedQuotientProductFT : LocallyOfFiniteType (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).2
local instance quotientMapAffine : IsAffineHom (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := L.quotientFieldBorelSaturatedOrbitMap_affine D m hm K
local instance quotientMapFlat : Flat (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := L.quotientFieldBorelSaturatedOrbitMap_flat D m hm K
local instance quotientMapSurjective : Surjective (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := L.quotientFieldBorelSaturatedOrbitMap_surjective D m hm K

theorem quotientFieldBorelSaturatedOrbitMap_isRegularEpi : IsRegularEpi (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  AffineCoverMorphismDescent.isRegularEpi (L.quotientFieldBorelSaturatedOrbitMap D m hm K)

theorem quotientFieldBorelSaturatedOrbitMap_effectiveEpi : EffectiveEpi (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  AffineCoverMorphismDescent.effectiveEpi (L.quotientFieldBorelSaturatedOrbitMap D m hm K)

variable {Z : Over (NaiveOrthogonal.Base (A := K))} (f : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⟶ Z)
  (hf : (L.quotientFieldBorelSaturatedRight D m hm K) ≫ f = fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object ≫ f)

include hf in
/-- Whole right invariance implies equality on every orbit fibre. -/
theorem quotientFieldBorelSaturatedInvariant_fibres
    (X : Over (NaiveOrthogonal.Base (A := K))) (g gprime : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))))
    (he : g ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = gprime ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K)) : g ≫ f = gprime ≫ f := by
  obtain ⟨h,hi,_⟩ := (L.quotientFieldBorelSaturatedOrbitMap_fibres D m hm K X g gprime).mp he
  have ht := congrArg (fun q => lift g h ≫ q) hf
  simp only [← Category.assoc,L.quotientFieldBorelSaturatedRight_on_tests,lift_fst] at ht
  have hg : g * (h ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K)) = gprime := by rw [hi,mul_inv_cancel_left]
  rw [hg] at ht
  exact ht.symm

include hf in
/-- Every target scheme over K owns ONE whole factor. No target geometry premise. -/
theorem quotientFieldBorelSaturatedQuotient_exists_unique : ∃! a : (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ Z, (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ a = f :=
  AffineCoverMorphismDescent.exists_unique_factor (L.quotientFieldBorelSaturatedOrbitMap D m hm K) f
    (L.quotientFieldBorelSaturatedInvariant_fibres D m hm K f hf)

def quotientFieldBorelSaturatedQuotientFactor : (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ Z :=
  (L.quotientFieldBorelSaturatedQuotient_exists_unique D m hm K f hf).choose

include hf in
theorem quotientFieldBorelSaturatedQuotientFactor_triangle : (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ (L.quotientFieldBorelSaturatedQuotientFactor D m hm K f hf) = f :=
  (L.quotientFieldBorelSaturatedQuotient_exists_unique D m hm K f hf).choose_spec.1

include hf in
theorem quotientFieldBorelSaturatedQuotientFactor_unique (a : (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ Z) (ha : (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ a = f) : a = (L.quotientFieldBorelSaturatedQuotientFactor D m hm K f hf) :=
  (L.quotientFieldBorelSaturatedQuotient_exists_unique D m hm K f hf).choose_spec.2 a ha

theorem quotientFieldBorelSaturatedInvariant_iff_factor :
    ((L.quotientFieldBorelSaturatedRight D m hm K) ≫ f = fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object ≫ f) ↔
      ∃! a : (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ Z, (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ a = f := by
  constructor
  · exact L.quotientFieldBorelSaturatedQuotient_exists_unique D m hm K f
  · rintro ⟨a,ha,_⟩
    rw [← ha,← Category.assoc,L.quotientFieldBorelSaturatedRight_invariant,Category.assoc]

def quotientFieldBorelSaturatedQuotientCofork : Cofork (fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object) (L.quotientFieldBorelSaturatedRight D m hm K) :=
  Cofork.ofπ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedRight_invariant D m hm K).symm

def quotientFieldBorelSaturatedQuotientCoforkIsColimit : IsColimit (L.quotientFieldBorelSaturatedQuotientCofork D m hm K) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let h := L.quotientFieldBorelSaturatedQuotient_exists_unique D m hm K s.π s.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

end LocalDensityMass.BasedLattice
