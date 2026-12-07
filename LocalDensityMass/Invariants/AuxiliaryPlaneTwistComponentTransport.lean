import LocalDensityMass.Invariants.HyperbolicResidueEvaluation
import LocalDensityMass.Invariants.HyperbolicExtension
import LocalDensityMass.Geometry.Components.OddComponents.TwistComponentRelation
import LocalDensityMass.Foundations.LatticeTheory.EvenIntegralWord
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMapCore

/-! In Lemma 7.9 (`lem:auxiliary-plane-twist`), the ordered extension transports
the relation on the reduced-kernel components. The normalized plane reflections
then evaluate the relation in the ambient group. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction NaiveOrthogonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "Stage(" K ", " i ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D i))
local notation "Res(" K ", " i ")" =>
  (@BasedLattice.componentResidueObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "U(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelObject A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Incl(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelSourceInclusion A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "UG(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelGroup A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Family(" t ")" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n _ D L t)
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Hom(" X ", " Y ")" => (@Quiver.Hom XBase _ X Y)
local notation "FamilyArrow(" t ", " i ", " j ", " hi ")" =>
  (@hyperbolicFamily_residueExtension A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n D L _ t i j hi)
local notation "ResPoint(" K ", " i ", " g ")" =>
  (@BasedLattice.integralResiduePoint A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i g)
local notation "P(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentInvariantScheme A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "C(" K ", " i ")" =>
  (@BasedLattice.componentTargetObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "AMap(" K ", " i ")" =>
  (@BasedLattice.residueComponentGroupMap A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "PMap(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentProjection A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "BMap(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentsToAmbient A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)
local notation "X" => affine (A := κ) κ

-- The map on reduced-kernel component schemes is obtained by the universal
-- quotient of the reduced kernel, not by the ambient relation calculation.
section Terminal

attribute [local irreducible] BasedLattice.residualReducedKernelObject
  BasedLattice.residualReducedKernelSourceInclusion
  BasedLattice.componentResidueProjection
  BasedLattice.geometricDilatationStage_identityDefect BasedLattice.multiHyperbolicSum

variable {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)

local notation "M" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n k D L t)
local notation "BoundL" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n L D 0 ≤ i)
local notation "BoundM" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ (n + 2 * k) M D 0 ≤ j)
local notation "aL" => AMap(L, i)
local notation "aM" => AMap(M, j)

attribute [local instance] nativeBinaryUGroup nativeBinaryUAffine nativeBinaryUFinite
  nativeBinaryLabelsGroup nativeBinaryGLabels

/-- Comparison of residue points for every integral point, used to identify the labels. -/
def orderedFamilyResidueCompatibility (hi : BoundL) : Prop :=
  ∀ x : Point L.gram A,
    let y : Point (BasedLattice.gram M) A := L.hyperbolicNaivePoint D t x
    let p : Hom(X, Res(L, i)) := ResPoint(L, i, x)
    let q : Hom(X, Res(M, j)) := ResPoint(M, j, y)
    let f : Hom(Res(L, i), Res(M, j)) := FamilyArrow(t, i, j, hi)
    p ≫ f = q

private theorem extendedReflectionLabel (hi : BoundL) (hj : BoundM)
    (g : Hom(C(L, i), C(M, j))) (hg : aL ≫ g = FamilyArrow(t, i, j, hi) ≫ aM)
    (hResidue : orderedFamilyResidueCompatibility L D t i j hi)
    (a : Fin k) (hs : t a ∈ L.residualIndices D)
    (hsM : t a ∈ (M).residualIndices D) :
    let cL : Hom(X, C(L, i)) := L.constantRationalLabelPoint D i hi
      (L.reflectionComponentElement D i (t a) hs)
    let cM : Hom(X, C(M, j)) := (M).constantRationalLabelPoint D j hj
      ((M).reflectionComponentElement D j (t a) hsM)
    cL ≫ g = cM := by
  intro cL cM
  obtain ⟨x, hx⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D (t a) hs
  let xL := L.integralReflectionNaivePoint D.uniformizer (t a) D.uniformizer_irreducible.ne_zero x hx
  let xM := L.hyperbolicNaivePoint D t xL
  have hcL : L.integralIsometryComponentHom D i xL =
      L.reflectionComponentElement D i (t a) hs :=
    L.integralIsometryComponentHom_reflection D i (t a) x hx
  have hcM : (M).integralIsometryComponentHom D j xM =
      (M).reflectionComponentElement D j (t a) hsM := by
    have hPlane : IsUnit ((M).integralQValue D.uniformizer (t a) (twistVector D L t a)) := by
      rw [twistVector_integralQValue]
      exact isUnit_one
    calc
      _ = L.hyperbolicGeometricComponentHom D t i j hi
          (L.integralIsometryComponentHom D i xL) :=
        (L.hyperbolicGeometricComponentHom_integralPoint D t i j hi xL).symm
      _ = (M).integralIsometryComponentHom D j (twistPlaneReflectionPoint D L t a) := by
        rw [hcL]
        exact L.hyperbolicGeometricComponentHom_reflectionPlane D t i j hi a x hx
      _ = _ := (M).integralIsometryComponentHom_reflection D j (t a) (twistVector D L t a) hPlane
  have hL := L.integralResiduePoint_component D i hi xL
  have hM := (M).integralResiduePoint_component D j hj xM
  rw [hcL] at hL
  rw [hcM] at hM
  let p : Hom(X, Res(L, i)) := ResPoint(L, i, xL)
  let q : Hom(X, Res(M, j)) := ResPoint(M, j, xM)
  let f : Hom(Res(L, i), Res(M, j)) := FamilyArrow(t, i, j, hi)
  have hPoint : p ≫ f = q :=
    hResidue xL
  have hpL : p ≫ aL = cL := hL
  have hpM : q ≫ aM = cM := hM
  calc
    _ = (p ≫ aL) ≫ g := congrArg (· ≫ g) hpL.symm
    _ = (p ≫ f) ≫ aM := by rw [Category.assoc, hg, ← Category.assoc]
    _ = _ := (congrArg (· ≫ aM) hPoint).trans hpM

/-- The map of reduced-kernel component schemes gives the label values at
normalized plane witnesses. The ambient arrow compares the individual
reflection values after the product relation has been transported. -/
theorem orderedTwistLabels_of_componentSquare (hi : BoundL) (hj : BoundM)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (f : Hom(P(L, i, hi), P(M, j, hj)))
    (g : Hom(C(L, i), C(M, j)))
    (hfMon :
      letI := L.reducedKernelComponentTargetGroup D i hi
      letI := (M).reducedKernelComponentTargetGroup D j hj
      IsMonHom f)
    (hg : aL ≫ g = FamilyArrow(t, i, j, hi) ≫ aM)
    (hSquare : f ≫ BMap(M, j, hj) = BMap(L, i, hi) ≫ g)
    (hResidue : orderedFamilyResidueCompatibility L D t i j hi)
    (hodd : ∀ a : Fin k, t a ∈ L.oddResidualIndices D) :
    ∃ f : (ComponentGalois.Labels (K := AlgebraicClosure κ) (U(L, i, hi))) →*
        (ComponentGalois.Labels (K := AlgebraicClosure κ) (U(M, j, hj))),
      ∀ a : Fin k,
        f (L.oddUComponentLabelOfSmoothnessAndCentre D i hi Smoothness ReductiveGroups ⟨t a, hodd a⟩) =
        (M).oddUComponentLabelOfSmoothnessAndCentre D j hj Smoothness ReductiveGroups
          ⟨t a, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd a⟩ := by
  letI := UG(L, i, hi)
  letI := UG(M, j, hj)
  letI := L.reducedKernelComponentTargetGroup D i hi
  letI := (M).reducedKernelComponentTargetGroup D j hj
  letI : IsMonHom f := hfMon
  let LabelsL := ComponentGalois.Labels (K := AlgebraicClosure κ) (U(L, i, hi))
  let LabelsM := ComponentGalois.Labels (K := AlgebraicClosure κ) (U(M, j, hj))
  let EL : LabelsL ≃* Hom(X, P(L, i, hi)) :=
    L.uComponentRationalEquivOfSmoothnessAndCentre D i hi Smoothness ReductiveGroups
  let EM : LabelsM ≃* Hom(X, P(M, j, hj)) :=
    (M).uComponentRationalEquivOfSmoothnessAndCentre D j hj Smoothness ReductiveGroups
  let ff : Hom(X, P(L, i, hi)) →* Hom(X, P(M, j, hj)) := GroupSchemeKernel.pointHom f X
  refine ⟨EM.symm.toMonoidHom.comp (ff.comp EL.toMonoidHom), ?_⟩
  intro a
  let o : ↥(L.oddResidualIndices D) := ⟨t a, hodd a⟩
  let oM : ↥((M).oddResidualIndices D) :=
    ⟨t a, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd a⟩
  letI := (M).reducedKernelComponentsToAmbient_closed_of_smoothness_and_centre D j hj Smoothness ReductiveGroups
  letI : Mono BMap(M, j, hj) := Over.mono_of_mono_left _
  apply EM.injective
  change EM (EM.symm (EL (L.oddUComponentLabelOfSmoothnessAndCentre D i hi Smoothness ReductiveGroups o) ≫ f)) =
    EM ((M).oddUComponentLabelOfSmoothnessAndCentre D j hj Smoothness ReductiveGroups oM)
  rw [MulEquiv.apply_symm_apply, L.oddUComponentLabel_value_of_smoothness_and_centre,
    (M).oddUComponentLabel_value_of_smoothness_and_centre]
  apply (cancel_mono BMap(M, j, hj)).mp
  rw [Category.assoc, hSquare, ← Category.assoc,
    L.oddUComponentPoint_triangle_of_smoothness_and_centre,
    (M).oddUComponentPoint_triangle_of_smoothness_and_centre]
  exact extendedReflectionLabel L D t i j hi hj g hg hResidue a
    (Finset.mem_filter.mp o.property).1 (Finset.mem_filter.mp oM.property).1

end Terminal

end LocalDensityMass.Manuscript.Section07
