import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelLangSurjectivity
import LocalDensityMass.Foundations.FiniteGroups.FiniteAffinePoints
import LocalDensityMass.Geometry.Components.RationalDescent.RationalFiniteFrobeniusFixed

/-! Exact rational Pi kernel/fibres and finite cardinal products.
The terminal surjectivity proof supplies every rational lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance piCountRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance piCountRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance piCountResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance piCountResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance piCountResidueSMul : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
local instance piCountResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance piCountKernelCommRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance piCountKernelAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance piCountKernelModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance piCountResidueFiniteType : Algebra.FiniteType κ (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier := inferInstance
  exact Algebra.FiniteType.baseChange (R := A) (A := (L.geometricDilatationStage D m).carrier) κ
local instance piCountKernelFiniteType : Algebra.FiniteType κ (L.identityKernelRing D m) :=
  Algebra.FiniteType.quotient κ _
local instance piCountInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) := L.componentTargetGroup D m
local instance piCountResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance schemePiCountResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance piCountResiduePoints : Group
    (𝟙_ (Over (Spec (.of κ))) ⟶ L.componentResidueObject D m) := inferInstance
local instance piCountOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _

local instance piCountKernelGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance piCountGroup : Group (L.extendedComponentGroup D m (AlgebraicClosure κ)) :=
  L.extendedComponentGroupStructure D m (AlgebraicClosure κ)

/-- The all-test kernel hom is literally the retained rational Pi. -/
theorem identityPiTestHom_rational :
    L.identityPiTestHom D m (𝟙_ _) = L.rationalPiPointHom D m := rfl

/-- Rational points of same kernel scheme equal the rational Pi group kernel. No separate kernel model is supplied. -/
def rationalPiKernelMulEquiv :
    ComponentPointGroup.Points (L.identityKernelObject D m) ≃*
      (L.rationalPiPointHom D m).ker :=
  L.identityKernelTestMulEquiv D m (𝟙_ _)

/-- Every whole point of the kernel equivalence is the inclusion. -/
theorem rationalPiKernelMulEquiv_val
    (p : ComponentPointGroup.Points (L.identityKernelObject D m)) :
    (L.rationalPiKernelMulEquiv D m p).val = p ≫ L.identityKernelInclusion D m := rfl

/-- All rational residue coefficients retain the quotient inclusion. -/
theorem rationalPiKernelMulEquiv_coordinates
    (p : ComponentPointGroup.Points (L.identityKernelObject D m)) :
    ComponentAffine.fieldPointCoordinates (L.rationalPiKernelMulEquiv D m p).val =
      (ComponentAffine.fieldPointCoordinates p).comp (L.identityKernelQuotient D m) :=
  ComponentAffine.fieldPointCoordinates_postcompose p (L.identityKernelQuotient D m)

/-- Every nonempty Pi fibre is the same rational kernel via left translation by its given lift, at every stage. -/
def rationalPiFibreAtLiftEquiv
    (g : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    ComponentPointGroup.Points (L.identityKernelObject D m) ≃
      ((L.rationalPiPointHom D m) ⁻¹' {L.rationalPiPointHom D m g}) :=
  (L.rationalPiKernelMulEquiv D m).toEquiv.trans
    ((L.rationalPiPointHom D m).fiberEquivKer g).symm

/-- The entire fibre point is the lift times the kernel inclusion. -/
theorem rationalPiFibreAtLiftEquiv_val
    (g : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)))
    (p : ComponentPointGroup.Points (L.identityKernelObject D m)) :
    (L.rationalPiFibreAtLiftEquiv D m g p).val = g * (show ComponentPointGroup.Points
        (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) from
          p ≫ L.identityKernelInclusion D m) := rfl

/-- Residue source has finitely many rational points at every stage. -/
theorem rationalSourcePoints_finite :
    Finite (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra.FiniteType κ (L.componentResidueRing D m) := inferInstance
  exact FiniteAffinePoints.finitePoints κ (L.componentResidueRing D m)

/-- Quotient kernel has finitely many rational points at every stage. -/
theorem rationalKernelPoints_finite :
    Finite (ComponentPointGroup.Points (L.identityKernelObject D m)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra.FiniteType κ (L.identityKernelRing D m) := inferInstance
  exact FiniteAffinePoints.finitePoints κ (L.identityKernelRing D m)

/-- Every rational fibre is finite by finite type, even before terminality. -/
theorem rationalPiFibre_finite
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    Finite ((L.rationalPiPointHom D m) ⁻¹' {q}) := by
  letI := L.rationalSourcePoints_finite D m
  infer_instance

/-- Kernel rational cardinal is positive; Nat.card does not hide infinitude. -/
theorem rationalKernelPoints_card_pos :
    0 < Nat.card (ComponentPointGroup.Points (L.identityKernelObject D m)) := by
  letI := L.rationalKernelPoints_finite D m
  exact Nat.card_pos

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- A rational section of same terminal Pi, chosen from the
 surjectivity. No Lang or surjectivity certificate is requested. -/
def rationalPiSection (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  Classical.choose (L.rationalPiPointHom_surjective D m hm q)

/-- The selected lift maps to the entire target point. -/
theorem rationalPiSection_value (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    L.rationalPiPointHom D m (L.rationalPiSection D m hm q) = q :=
  Classical.choose_spec (L.rationalPiPointHom_surjective D m hm q)

/-- Every terminal rational target fibre equals kernel points. -/
def rationalPiFibreEquiv (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    ComponentPointGroup.Points (L.identityKernelObject D m) ≃
      ((L.rationalPiPointHom D m) ⁻¹' {q}) :=
  (L.rationalPiFibreAtLiftEquiv D m (L.rationalPiSection D m hm q)).trans
    (Set.equivOfEq (congrArg
      (fun y => (L.rationalPiPointHom D m) ⁻¹' {y})
      (L.rationalPiSection_value D m hm q)))

/-- Entire fibre construction retains the chosen rational lift and inclusion. -/
theorem rationalPiFibreEquiv_val (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)))
    (p : ComponentPointGroup.Points (L.identityKernelObject D m)) :
    (L.rationalPiFibreEquiv D m hm q p).val =
      L.rationalPiSection D m hm q * (show ComponentPointGroup.Points
        (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) from
          p ≫ L.identityKernelInclusion D m) := rfl

/-- Whole rational source set decomposes into same target and kernel
points. This equivalence makes no group-section or direct-product group claim. -/
def rationalPiKernelProductEquiv (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) ≃
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) ×
      ComponentPointGroup.Points (L.identityKernelObject D m) :=
  (FiniteAffinePoints.kernelProductEquiv (L.rationalPiPointHom D m)
    (L.rationalPiPointHom_surjective D m hm)).trans
    (Equiv.prodCongr (Equiv.refl _) (L.rationalPiKernelMulEquiv D m).toEquiv.symm)

/-- The decomposition's first projection is the whole rational Pi point. -/
theorem rationalPiKernelProductEquiv_fst (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (g : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    (L.rationalPiKernelProductEquiv D m hm g).1 = L.rationalPiPointHom D m g := rfl

/-- Every terminal rational Pi fibre has the finite kernel cardinal. -/
theorem rationalPiFibre_card (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    Nat.card ((L.rationalPiPointHom D m) ⁻¹' {q}) =
      Nat.card (ComponentPointGroup.Points (L.identityKernelObject D m)) :=
  Nat.card_congr (L.rationalPiFibreEquiv D m hm q).symm

/-- Exact finite rational count product for same terminal Pi. -/
theorem rationalPi_card (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) =
      Nat.card (ComponentPointGroup.Points (L.identityKernelObject D m)) *
      Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) := by
  rw [Nat.card_congr (L.rationalPiKernelProductEquiv D m hm), Nat.card_prod, Nat.mul_comm]

/-- Same decomposition with the target labelled by its Frobenius-fixed component. This remains an ordinary set equivalence. -/
def rationalPiFrobeniusKernelProductEquiv
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  (L.rationalPiKernelProductEquiv D m hm).trans
    (Equiv.prodCongr (L.rationalTargetFrobeniusFixedClassesEquiv D m).toEquiv (Equiv.refl _))

/-- All finite normal-field actors give the same exact target factor. -/
theorem rationalPi_card_finiteActors (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) =
      Nat.card (ComponentPointGroup.Points (L.identityKernelObject D m)) *
      Nat.card (RepresentationFixedPoints.fixedSubgroup
        (L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ))) := by
  rw [rationalPi_card, rationalTargetFiniteFixedClassesEquiv_card]
  exact hm

/-- Canonical A-reflection supplies its rational fibre lift at every
stage. No terminality or arbitrary chosen section is needed for this fibre. -/
def rationalPiReflectionFibreEquiv (j : ℕ) (hj : j ∈ L.residualIndices D) :
    ComponentPointGroup.Points (L.identityKernelObject D m) ≃
      ((L.rationalPiPointHom D m) ⁻¹' {L.rationalReflectionTargetPoint D m j hj}) :=
  (L.rationalPiFibreAtLiftEquiv D m (L.rationalReflectionSourcePoint D m j hj)).trans
    (Set.equivOfEq (congrArg
      (fun y => (L.rationalPiPointHom D m) ⁻¹' {y})
      (L.rationalReflectionSourcePoint_pi D m j hj)))

/-- Whole canonical reflection fibre retains same reflection,
group multiplication and full kernel inclusion. -/
theorem rationalPiReflectionFibreEquiv_val (j : ℕ) (hj : j ∈ L.residualIndices D)
    (p : ComponentPointGroup.Points (L.identityKernelObject D m)) :
    (L.rationalPiReflectionFibreEquiv D m j hj p).val =
      L.rationalReflectionSourcePoint D m j hj * (show ComponentPointGroup.Points
        (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) from
          p ≫ L.identityKernelInclusion D m) := rfl

/-- The target factor is exactly the fixed subgroup of the q-power Frobenius actor, retaining the same finite representation. -/
theorem rationalPi_card_frobenius (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) =
      Nat.card (ComponentPointGroup.Points (L.identityKernelObject D m)) *
      Nat.card (RepresentationFixedPoints.automorphismFixedSubgroup (L.finiteFrobeniusClassActor D m)) := by
  rw [rationalPi_card, rationalTargetFrobeniusFixedClassesEquiv_card]
  exact hm
end LocalDensityMass.BasedLattice
