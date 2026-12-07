import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import LocalDensityMass.Foundations.Smoothness.TangentSmoothness
import LocalDensityMass.Geometry.Residual.IdentityResidualSmoothSmoothness
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelTriviality

/-! The map on invariant quotients, using dominance of squaring on the
residual identity group and the proved tangent smoothness criterion. -/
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

local instance bridgeQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance bridgeHGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance bridgeKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) :=
  L.quotientResidualIdentityKernelGroup D m hm
local instance bridgeQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance bridgeKAffine : IsAffine (L.quotientResidualIdentityKernelObject D m hm).left :=
  (L.quotientResidualIdentityKernel_geometry D m hm).1
local instance bridgeKFT :
    LocallyOfFiniteType (L.quotientResidualIdentityKernelObject D m hm).hom :=
  (L.quotientResidualIdentityKernel_geometry D m hm).2
local instance bridgeFactorHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) :=
  L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance bridgeInclusionHom : IsMonHom (L.quotientResidualIdentityKernelInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom _

/-- Every whole kernel point over the algebraic closure factors through the reduced kernel. -/
theorem quotientWholeKernelClosurePoint_eq_one
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.quotientResidualIdentityKernelObject D m hm) : p = 1 := by
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  let K := L.quotientResidualIdentityKernelObject D m hm
  let i := L.quotientResidualIdentityKernelInclusion D m hm
  letI : IsAffine X.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing X) := inferInstance
  obtain ⟨a, ha⟩ := (AffineGroupReduction.pointHom_bijective K X).2 p
  change X ⟶ L.quotientReducedKernelObject D m hm at a
  change a ≫ L.quotientReducedKernelToWhole D m hm = p at ha
  have hp : p ≫ i = 1 := calc
    p ≫ i = (a ≫ L.quotientReducedKernelToWhole D m hm) ≫ i :=
      (congrArg (fun b : X ⟶ K => b ≫ i) ha).symm
    _ = a ≫ L.quotientReducedKernelInclusion D m hm := Category.assoc a _ i
    _ = 1 := L.quotientReducedKernel_allScheme D m hm X a
  letI : Mono i := GroupSchemeKernel.inclusion_mono _
  apply (cancel_mono i).mp
  rw [hp, MonObj.one_comp]

/-- Reducedness of the whole kernel upgrades closure points to the whole inclusion. -/
theorem quotientWholeKernel_inclusion_eq_one :
    L.quotientResidualIdentityKernelInclusion D m hm = 1 := by
  letI : IsReduced (L.quotientResidualIdentityKernelObject D m hm).left :=
    L.quotientWholeKernel_reduced_of_smoothness D m hm
      (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  rw [L.quotientWholeKernelClosurePoint_eq_one D m hm p,
    MonObj.one_comp, MonObj.comp_one]

/-- Every scheme test has trivial q-kernel, including nonreduced tests. -/
private theorem quotientWholeKernel_allScheme_eq_one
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
        (L.quotientWholeKernel_inclusion_eq_one D m hm)
    _ = 1 := MonObj.comp_one a

/-- Whole all-scheme unit kernel gives q a categorical mono. -/
private theorem quotientResidualIdentityFactor_mono :
    Mono (L.identityRightInvariantResidualIdentityFactor D m hm) := by
  constructor
  intro X g h he
  have hz : (g*h⁻¹) ≫ L.identityRightInvariantResidualIdentityFactor D m hm = 1 := by
    rw [MonObj.mul_comp,GrpObj.inv_comp,he,mul_inv_cancel]
  exact mul_inv_eq_one.mp (L.quotientWholeKernel_allScheme_eq_one D m hm X (g*h⁻¹) hz)

/-- Faithfully flat q is an Iso after its whole kernel vanishes. -/
private theorem quotientResidualIdentityFactor_isIso :
    IsIso (L.identityRightInvariantResidualIdentityFactor D m hm) := by
  let q := L.identityRightInvariantResidualIdentityFactor D m hm
  letI : Mono q := L.quotientResidualIdentityFactor_mono D m hm
  letI : IsFinite q.left := (L.residualQuotient_finite_fppf D m hm).1
  letI : LocallyOfFinitePresentation q.left := (L.residualQuotient_finite_fppf D m hm).2.2.2
  letI : Flat q.left := (L.residualQuotient_finite_fppf D m hm).2.1
  letI : Surjective q.left := (L.residualQuotient_finite_fppf D m hm).2.2.1
  letI : IsIso ((Over.forget (NaiveOrthogonal.Base (A := κ))).map q) :=
    Flat.isIso_of_surjective_of_mono q.left
  exact isIso_of_reflects_iso q (Over.forget (NaiveOrthogonal.Base (A := κ)))

/-- The Q-to-H0 map, with its whole inverse. -/
def quotientResidualIdentityIso :
    L.identityRightInvariantObject D m hm ≅ L.residualIdentityObject D := by
  letI := L.quotientResidualIdentityFactor_isIso D m hm
  exact asIso (L.identityRightInvariantResidualIdentityFactor D m hm)

/-- Entire forward map is the same q, without transport. -/
theorem quotientResidualIdentityIso_hom :
    (L.quotientResidualIdentityIso D m hm).hom =
      L.identityRightInvariantResidualIdentityFactor D m hm := rfl

/-- Both whole Q-H0 Iso legs are group morphisms. -/
theorem quotientResidualIdentityIso_group :
    IsMonHom (L.quotientResidualIdentityIso D m hm).hom ∧
      IsMonHom (L.quotientResidualIdentityIso D m hm).inv := by
  let e := L.quotientResidualIdentityIso D m hm
  letI : IsMonHom e.hom := by
    change IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm)
    infer_instance
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom e⟩

/-- Eta/q factorization retains the whole restricted phi. -/
theorem quotientResidualIdentityIso_triangle :
    L.identityRightInvariantProjection D m hm ≫
      (L.quotientResidualIdentityIso D m hm).hom =
      L.identityResidualMapToIdentity D m hm := by
  rw [quotientResidualIdentityIso_hom,
    identityRightInvariantResidualIdentityFactor_source]
end LocalDensityMass.BasedLattice
