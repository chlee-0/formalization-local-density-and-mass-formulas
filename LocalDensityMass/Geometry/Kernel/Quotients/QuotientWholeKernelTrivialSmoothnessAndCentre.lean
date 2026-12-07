import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientWholeKernelCentreSmoothness
import LocalDensityMass.Foundations.GroupCentres.QuotientCentreCentre
import LocalDensityMass.Foundations.AffineGeometry.Points.DiagonalizableTwoPowerPoint
import LocalDensityMass.Geometry.Kernel.Unipotence.QuotientKernelUnipotence

/-! The finite étale kernel K is trivial by its central inclusion, lifts over extensions of
2-power degree, and the multiplicative-type criterion for the centre. -/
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
local instance trivialWholeQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance trivialWholeHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance trivialWholeKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance trivialWholeqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance trivialWholeInclusionHom : IsMonHom (L.quotientResidualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_isMonHom _
local instance trivialWholeQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance trivialWholeHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance trivialWholeQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance trivialWholeKAffine : IsAffine (L.quotientResidualIdentityKernelObject D m hm).left := (L.quotientResidualIdentityKernel_geometry D m hm).1
local instance trivialWholeKFT : LocallyOfFiniteType (L.quotientResidualIdentityKernelObject D m hm).hom := (L.quotientResidualIdentityKernel_geometry D m hm).2
local instance trivialWholeCentreGroup : GrpObj (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) := AffineCenter.centerGroup _
local instance trivialWholeCentreInclusionHom : IsMonHom (AffineCenter.centerInclusion (L.identityRightInvariantObject D m hm)) := AffineCenter.centerInclusion_isMonHom _
local instance trivialWholeCentreAffine : IsAffine (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)).left := inferInstanceAs (IsAffine (Spec _))

/-- Two-power whole kernel points die under the whole centre's characters. -/
theorem quotientWholeKernelClosurePoint_eq_one_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.quotientResidualIdentityKernelObject D m hm) : p = 1 := by
  let C := AffineCenter.centerObject (L.identityRightInvariantObject D m hm)
  let c := L.quotientWholeKernelToWholeCentreOfSmoothness D m hm Smoothness
  letI : IsMonHom c := L.quotientWholeKernelToWholeCentre_isMonHom_of_smoothness D m hm Smoothness
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let B := Over.pullback d
  let CK := B.obj C
  letI : GrpObj CK := Functor.grpObjObj
  letI : IsAffineHom C.hom := isAffineHom_of_isAffine C.hom
  letI : IsAffine CK.left := inferInstanceAs (IsAffine (pullback C.hom d))
  let X := 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
  letI : IsAffine X.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  let T := NaiveOrthogonal.globalRing X
  letI : _root_.IsReduced T := inferInstance
  let R := NaiveOrthogonal.globalRing CK
  letI : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ) R) := AffineFieldFlat.coordinateGroup CK
  letI : IsMonHom (ComponentAffine.globalIso CK).hom := CategoryTheory.isMonHom_ofIso _
  let e := (ScalarFiber.pointsMulEquiv d C).symm.trans
    ((ScalarFiber.preIsoPoints CK (ComponentAffine.globalIso X).symm).trans
      (ScalarFiber.postIsoPoints (ComponentAffine.globalIso CK)
        (AffineEtaleReduction.affine (A := AlgebraicClosure κ) T)))
  let pc : Over.mk d ⟶ C := p ≫ c
  obtain ⟨r,hr⟩ := L.quotientKernelClosurePoints_isTwoGroup D m hm p
  let f := GroupSchemeKernel.pointHom c (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))
  have hc0 : (f p)^(2^r) = 1 := by rw [← map_pow,hr,map_one]
  have hc : pc^(2^r) = 1 := hc0
  have hw : (e pc)^(2^r) = 1 := by rw [← map_pow,hc,map_one]
  obtain ⟨I,b,hΔ,hε⟩ := L.quotientWholeCentre_geometric_groupLikeBasis_of_centre D m hm ReductiveGroups (AlgebraicClosure κ)
  have he : e pc = 1 :=
    SchemeLinear.two_power_point_eq_one R b hΔ hε T (e pc) r hw
  have hpC0 : pc = 1 := e.injective (he.trans (map_one e).symm)
  have hpC : p ≫ c = 1 := hpC0
  let i := L.quotientResidualIdentityKernelInclusion D m hm
  letI : Mono i := GroupSchemeKernel.inclusion_mono _
  apply (cancel_mono i).mp
  calc
    p ≫ i = (p ≫ c) ≫ AffineCenter.centerInclusion (L.identityRightInvariantObject D m hm) := by
      rw [Category.assoc,L.quotientWholeKernelToWholeCentre_triangle_of_smoothness D m hm Smoothness]
    _ = 1 := by rw [hpC,MonObj.one_comp]
    _ = (1 : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ _) ≫ i := (MonObj.one_comp i).symm

/-- Whole reduced K is detected, without replacing K by its reduction. -/
theorem quotientWholeKernel_inclusion_eq_one_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    L.quotientResidualIdentityKernelInclusion D m hm = 1 := by
  letI : IsReduced (L.quotientResidualIdentityKernelObject D m hm).left := L.quotientWholeKernel_reduced_of_smoothness D m hm Smoothness
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  rw [L.quotientWholeKernelClosurePoint_eq_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups p,MonObj.one_comp,MonObj.comp_one]

/-- Whole kernel is the unit scheme, with group unit inverse. -/
def quotientWholeKernelUnitIsoOfSmoothnessAndCentre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    L.quotientResidualIdentityKernelObject D m hm ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) := by
  let i := L.quotientResidualIdentityKernelInclusion D m hm
  letI : Mono i := GroupSchemeKernel.inclusion_mono _
  refine ⟨toUnit _,η[_],?_,Subsingleton.elim _ _⟩
  apply (cancel_mono i).mp
  rw [show i = 1 from L.quotientWholeKernel_inclusion_eq_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
    MonObj.comp_one,Category.id_comp]

/-- Both unit-Iso legs preserve the categorical group. -/
theorem quotientWholeKernel_unitIso_group_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    IsMonHom (L.quotientWholeKernelUnitIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
      IsMonHom (L.quotientWholeKernelUnitIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := by
  let e := L.quotientWholeKernelUnitIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : IsMonHom e.hom := by
    change IsMonHom (toUnit (L.quotientResidualIdentityKernelObject D m hm))
    infer_instance
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom e⟩

/-- Every scheme test has trivial q-kernel, including nonreduced tests. -/
theorem quotientWholeKernel_allScheme_eq_one_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityRightInvariantObject D m hm)
    (hp : p ≫ L.identityRightInvariantResidualIdentityFactor D m hm = 1) : p = 1 := by
  let q := L.identityRightInvariantResidualIdentityFactor D m hm
  let a : X ⟶ L.quotientResidualIdentityKernelObject D m hm :=
    GroupSchemeKernel.lift q p hp
  have ha : a ≫ L.quotientResidualIdentityKernelInclusion D m hm = p :=
    GroupSchemeKernel.lift_inclusion q p hp
  calc
    p = a ≫ L.quotientResidualIdentityKernelInclusion D m hm := ha.symm
    _ = a ≫ (1 : L.quotientResidualIdentityKernelObject D m hm ⟶
        L.identityRightInvariantObject D m hm) :=
      congrArg (fun z => a ≫ z)
        (L.quotientWholeKernel_inclusion_eq_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    _ = 1 := MonObj.comp_one a

/-- Whole all-scheme unit kernel gives q a categorical mono. -/
theorem quotientResidualIdentityFactor_mono_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    Mono (L.identityRightInvariantResidualIdentityFactor D m hm) := by
  constructor
  intro X g h he
  have hz : (g*h⁻¹) ≫ L.identityRightInvariantResidualIdentityFactor D m hm = 1 := by
    rw [MonObj.mul_comp,GrpObj.inv_comp,he,mul_inv_cancel]
  exact mul_inv_eq_one.mp (L.quotientWholeKernel_allScheme_eq_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups X (g*h⁻¹) hz)

/-- Faithfully flat q is an Iso after its whole kernel vanishes. -/
theorem quotientResidualIdentityFactor_isIso_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    IsIso (L.identityRightInvariantResidualIdentityFactor D m hm) := by
  let q := L.identityRightInvariantResidualIdentityFactor D m hm
  letI : Mono q := L.quotientResidualIdentityFactor_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  letI : IsFinite q.left := (L.residualQuotient_finite_fppf D m hm).1
  letI : LocallyOfFinitePresentation q.left := (L.residualQuotient_finite_fppf D m hm).2.2.2
  letI : Flat q.left := (L.residualQuotient_finite_fppf D m hm).2.1
  letI : Surjective q.left := (L.residualQuotient_finite_fppf D m hm).2.2.1
  letI : IsIso ((Over.forget (NaiveOrthogonal.Base (A := κ))).map q) :=
    Flat.isIso_of_surjective_of_mono q.left
  exact isIso_of_reflects_iso q (Over.forget (NaiveOrthogonal.Base (A := κ)))

/-- The Q-to-H0 map, with its whole inverse. -/
def quotientResidualIdentityIsoOfSmoothnessAndCentre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    L.identityRightInvariantObject D m hm ≅ L.residualIdentityObject D := by
  letI := L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact asIso (L.identityRightInvariantResidualIdentityFactor D m hm)

/-- Entire forward map is the same q, without transport. -/
theorem quotientResidualIdentityIso_hom_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    (L.quotientResidualIdentityIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom =
      L.identityRightInvariantResidualIdentityFactor D m hm := rfl

/-- Both whole Q-H0 Iso legs are group morphisms. -/
theorem quotientResidualIdentityIso_group_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    IsMonHom (L.quotientResidualIdentityIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
      IsMonHom (L.quotientResidualIdentityIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := by
  let e := L.quotientResidualIdentityIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : IsMonHom e.hom := by
    change IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm)
    infer_instance
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom e⟩

/-- Eta/q factorization retains the whole restricted phi. -/
theorem quotientResidualIdentityIso_triangle_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    L.identityRightInvariantProjection D m hm ≫
      (L.quotientResidualIdentityIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom =
      L.identityResidualMapToIdentity D m hm := by
  rw [quotientResidualIdentityIso_hom_of_smoothness_and_centre,
    identityRightInvariantResidualIdentityFactor_source]
end LocalDensityMass.BasedLattice

