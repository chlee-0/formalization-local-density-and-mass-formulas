import LocalDensityMass.Geometry.Components.OddComponents.TwistComponentRelation
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorLang
import LocalDensityMass.Foundations.GroupSchemes.TopIndependence
import LocalDensityMass.Invariants.BinaryPlaneGaussSigns

/-!
At the end of Lemma 7.9 and in the independence argument of
`prop:beta-all-relations`, the transported reflections generate the
subgroup to which the extension restricts. The ordered reflection
transport supplies the component-one premise for the multi-plane twist
involution in the ambient group. The Lang lift then yields the isometry
used in the Gauss-sum contradiction.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

-- A relation on any ordered subset of odd labels forces the product of its
-- plane reflections to have ambient component one at the specified stage.
variable (hOrdered : type_of%
  @BasedLattice.twistInvolution_component_eq_one_of_relation.{u})

include hOrdered

section RestrictedIsometry

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

local instance nativeComponentRelations_inst1 : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- The ordered component-one witness permits restriction of the descent datum to the identity-component left torsor. Lift the very Lang
point on that torsor in the same descended scheme, with matrix `gP`. -/
theorem of_inputs_twistIntegralIsometry_exists_of_restrictedTorsor
    (L : BasedLattice A F n) (D : DyadicBase A κ)
    (mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (T : Finset ℕ) (hT : T ⊆ L.oddResidualIndices D)
    (hmM : (multiHyperbolicSum D L (fun j : Fin T.card =>
      ((T.orderIsoOfFin rfl) j).val)).geometricDilatationStage_identityDefect D 0 ≤ mM)
    (τ : A) (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1)
    (relation :
      letI := L.uComponentCommGroupOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
      (∏ j : ↥T, L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
        ⟨j.val, hT j.property⟩) = 1) :
    let t : Fin T.card → ℕ := fun j => ((T.orderIsoOfFin rfl) j).val
    ∃ φ : latticeTwistDescendedRing D L t mM τ →ₐ[A] A,
      ∃ e : (multiTwistedSum D L t τ).IntegralIsometry (multiHyperbolicSum D L t),
        (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
          ((multiHyperbolicSum D L t).stageNaivePoint D mM
            ((latticeTwistFixedPointEquiv D L t mM τ).symm φ).1).matrix * twistMatrixP D L t τ := by
  let t : Fin T.card → ℕ := fun j => ((T.orderIsoOfFin rfl) j).val
  have hR := hOrdered L D mL hmL Smoothness ReductiveGroups mM T hT relation
  -- The two discarded equalities certify that the residue of φ is the
  -- Image of the restricted torsor point, not a different point.
  obtain ⟨r, φ, hred, hincl, e, he⟩ :=
    twistRestrictedTorsorLangPointLift D L t mM τ hmM hR
  exact ⟨φ, e, he⟩

end RestrictedIsometry

section GaussIndependence

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaLabelsFinite

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

local instance nativeComponentRelations_inst2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance nativeComponentRelations_inst3 : Algebra (ZMod 2) κ := ZMod.algebra κ 2

local notation "NativeLabels" => ComponentGalois.Labels (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)
local notation "nativeCommGroup" => L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
local notation "nativeSquareOne" => L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
local notation "oddLabel" => L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups

/-- A nonempty subset of the path tops cannot have product one:
the ordered-extension Lang isometry contradicts the least-index Gauss
contrast computed using the canonical trace signs. -/
theorem scheme_topProduct_ne_one_of_smoothness_and_centre
    (T : Finset ℕ) (hT : T ⊆ L.topIndices D) (hne : T.Nonempty)
    (hOdd : T ⊆ L.oddResidualIndices D) :
    letI : CommGroup NativeLabels := nativeCommGroup
    (∏ i : ↥T, oddLabel ⟨i.val, hOdd i.property⟩) ≠ 1 := by
  classical
  letI : CommGroup NativeLabels := nativeCommGroup
  change (∏ i : ↥T, oddLabel ⟨i.val, hOdd i.property⟩) = 1 → False
  intro relation
  obtain ⟨x, hx⟩ := FiniteTrace.trace_surjective κ 1
  obtain ⟨τ, hτx⟩ := D.reduction_surjective x
  have hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1 := by
    rw [hτx, hx]
  let j := T.min' hne
  -- At the least top, the norm group has the valuation gap. The contrast
  -- lemma uses that gap to obtain the primitive character and its nonzero
  -- average on L, then multiplicativity with all higher planes equal to one.
  have hmin := (L.mem_topIndices D j).mp (hT (Finset.min'_mem T hne))
  obtain ⟨χ, hχ, hG, hH, hTw, hcontrast⟩ :=
    BasedLattice.gaussSum_twist_contrast_of_binary_signs D L T hne j rfl hmin.2 τ
      (LocalDensityMass.Manuscript.Section07.gaussSum_hyperbolicPlane (F := F) D j)
      (LocalDensityMass.Manuscript.Section07.gaussSum_twistedPlane (F := F) D j τ hτ)
  let t : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
  let mM := (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0
  obtain ⟨φ, e, he⟩ :=
    of_inputs_twistIntegralIsometry_exists_of_restrictedTorsor hOrdered
      L D m mM hm Smoothness ReductiveGroups T hOdd le_rfl τ hτ relation
  -- The integral isometry supplied by the lift equates the two opposing
  -- nonzero sums.
  exact hcontrast (gaussSum_of_integralIsometry D _ _
    (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap)
    ((Matrix.isUnit_iff_isUnit_det _).mpr e.coordinate_det_isUnit)
    e.gram_congruence.symm _ χ)

/-- Binary linear dependence is exactly the subset product just excluded. -/
theorem scheme_topLabels_linearIndependent_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun i : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩)) :=
  L.topLabels_linearIndependent_of_product_ne_one D m hm Smoothness ReductiveGroups
    (scheme_topProduct_ne_one_of_smoothness_and_centre hOrdered L D m hm Smoothness ReductiveGroups)

/-- The edge span is the kernel of the evaluation map.
The quotient calculation takes the independence of these same top labels. -/
theorem scheme_relationEvaluation_ker_eq_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearMap.ker (L.relationEvaluationOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) =
      (L.canonicalComponentRelations D).relationSpace :=
  L.relationEvaluation_ker_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    (scheme_topLabels_linearIndependent_of_smoothness_and_centre hOrdered L D m hm Smoothness ReductiveGroups)

end GaussIndependence

end LocalDensityMass.Manuscript.Section07
