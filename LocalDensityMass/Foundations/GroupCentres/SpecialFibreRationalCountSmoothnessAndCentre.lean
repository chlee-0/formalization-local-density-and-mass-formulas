import LocalDensityMass.Foundations.GroupCentres.FiniteExtensionWitnessSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupCentres.UVarietyProductSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupSchemes.RationalPiCounts
import LocalDensityMass.Geometry.Components.OddComponents.OddComponentBetaSmoothnessAndCentre

/-! The rational-point count from the special-fibre structure theorem.
No numeric model,point-count certificate or physical volume exponent is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteAffineSpacePointCount
attribute [local instance] Over.cartesianMonoidalCategory
variable (k E : Type u) [Field k] [CommRing E] [Algebra k E]

/-- Affine-space field-test coordinates. -/
def pointsEquiv (d : ℕ) :
    (AffineEtaleReduction.affine (A := k) E ⟶ FiniteAffineSpaceCoordinates.coordinateAlgebra k d) ≃ (Fin d → E) :=
  (FiniteAffineSpaceCoordinates.polynomialIso k d).symm.homToEquiv |>.trans
    ((AffineEtaleReduction.coordinatesEquiv (MvPolynomial (Fin d) k)).trans
      { toFun := fun f i => f (MvPolynomial.X i)
        invFun := MvPolynomial.aeval
        left_inv := fun f => MvPolynomial.algHom_ext (fun i => MvPolynomial.aeval_X _ i)
        right_inv := fun v => funext (fun i => MvPolynomial.aeval_X v i) })

theorem card (d : ℕ) :
    Nat.card (AffineEtaleReduction.affine (A := k) E ⟶ FiniteAffineSpaceCoordinates.coordinateAlgebra k d) = Nat.card E ^ d := by
  rw [Nat.card_congr (pointsEquiv k E d),Nat.card_fun,Nat.card_fin]
end LocalDensityMass.FiniteAffineSpacePointCount

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance specialFibreCountGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance specialFibreCountHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance specialFibreCountPiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance specialFibreCountPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local notation "X" => AffineEtaleReduction.affine (A := κ) κ


include Smoothness ReductiveGroups in
theorem special_fibre_uComponentPoints_card_of_smoothness_and_centre :
    Nat.card (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) =
      2 ^ L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups :=
  (Nat.card_congr (L.uComponentRationalEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).toEquiv.symm).trans
    (L.uComponent_card_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
/-- This is an ordinary set equivalence,not a direct-product GROUP claim for U. -/
def specialFibreURationalPointsEquivOfSmoothnessAndCentre :
    (X ⟶ L.residualReducedKernelObject D m hm) ≃
      (Fin (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) → κ) × (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) :=
  (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).symm.homToEquiv |>.trans
    (homEquivToProd.trans (Equiv.prodCongr (FiniteAffineSpacePointCount.pointsEquiv κ κ (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2)) (Equiv.refl _)))

include Smoothness ReductiveGroups in
theorem special_fibre_uRationalPoints_card_of_smoothness_and_centre :
    Nat.card (X ⟶ L.residualReducedKernelObject D m hm) =
      2 ^ L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups * Fintype.card κ ^ (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
  have hf : Nat.card (Fin (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) → κ) = Fintype.card κ ^ (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
  rw [Nat.card_congr (L.specialFibreURationalPointsEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups),
    Nat.card_prod,hf,L.special_fibre_uComponentPoints_card_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,Nat.mul_comm]

include Smoothness in
/-- The whole phi point kernel maps to U only through the whole-kernel reduction Iso. No field-point replacement of a nonreduced ideal. -/
def specialFibreRationalKernelEquivOfSmoothness :
    (GroupSchemeKernel.pointHom (L.residualProductMap D m hm) X).ker ≃
      (X ⟶ L.residualReducedKernelObject D m hm) :=
  (GroupSchemeKernel.pointsEquiv (L.residualProductMap D m hm) X).symm.trans
    (L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ) Smoothness).homToEquiv

include Smoothness in
theorem special_fibre_rationalKernelEquiv_inclusion_of_smoothness
    (p : (GroupSchemeKernel.pointHom (L.residualProductMap D m hm) X).ker) :
    L.specialFibreRationalKernelEquivOfSmoothness D m hm Smoothness p ≫
      L.residualReducedKernelSourceInclusion D m hm = p.val := by
  let i := L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ) Smoothness
  let a : X ⟶ L.residualKernelObject D m hm :=
    (GroupSchemeKernel.pointsEquiv (L.residualProductMap D m hm) X).symm p
  change (a ≫ i.hom) ≫ (L.residualReducedKernelInclusion D m hm ≫
    L.residualKernelInclusion D m hm) = p.val
  have hi : i.inv = L.residualReducedKernelInclusion D m hm :=
    L.residualKernelReductionIso_inv_of_smoothness D m hm (AlgebraicClosure κ) Smoothness
  rw [← hi,← Category.assoc,Category.assoc a,i.hom_inv_id,Category.comp_id]
  exact congrArg Subtype.val ((GroupSchemeKernel.pointsEquiv (L.residualProductMap D m hm) X).apply_symm_apply p)

/-- Source rational points are finite by the finite-type
coordinate algebra,independently of the smoothness and center criteria or the proposed cardinal formula. -/
theorem special_fibre_rationalPoints_finite : Finite (X ⟶ L.componentResidueObject D m) := by
  letI : Finite (ComponentPointGroup.Points (L.componentResidueObject D m)) :=
    L.rationalSourcePoints_finite D m
  apply Finite.of_injective (fun p : X ⟶ L.componentResidueObject D m =>
    (ComponentAffine.sameFieldTestIso (k := κ)).inv ≫ p)
  intro p q h
  have he := congrArg (fun f => (ComponentAffine.sameFieldTestIso (k := κ)).hom ≫ f) h
  simpa only [Iso.hom_inv_id_assoc] using he

include Smoothness ReductiveGroups in
/-- The special-fibre rational-point count, with group-scheme
points,component beta and the proved nonnegative affine dimension. -/
theorem special_fibre_rationalPoints_card_of_smoothness_and_centre :
    Nat.card (X ⟶ L.componentResidueObject D m) =
      2 ^ L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups * Fintype.card κ ^ (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D), L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) *
        Nat.card (X ⟶ L.residualProductTarget D) := by
  letI := L.special_fibre_rationalPoints_finite D m
  let f := GroupSchemeKernel.pointHom (L.residualProductMap D m hm) X
  have hs : Function.Surjective f :=
    L.special_fibre_finiteExtension_surjective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups κ
  letI : Finite (X ⟶ L.residualProductTarget D) := Finite.of_surjective f hs
  calc
    _ = Nat.card f.ker * Nat.card (X ⟶ L.residualProductTarget D) :=
      FiniteAffinePoints.card_kernel_product f hs
    _ = _ := by
      rw [Nat.card_congr (L.specialFibreRationalKernelEquivOfSmoothness D m hm Smoothness),
        L.special_fibre_uRationalPoints_card_of_smoothness_and_centre D m hm Smoothness ReductiveGroups]
end LocalDensityMass.BasedLattice
