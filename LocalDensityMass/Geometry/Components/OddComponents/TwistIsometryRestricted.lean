import LocalDensityMass.Geometry.Components.OddComponents.TwistComponentRelation
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorLang

/-! The prescribed lift of the restricted Lang point gives the
integral isometry in the auxiliary-plane twist. -/

noncomputable section

open IsLocalRing
open scoped BigOperators

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

local instance restrictedIsometryPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

set_option maxHeartbeats 1000000 in
/-- An ordered subset of the odd labels with product one gives the integral
isometry between its twisted and hyperbolic sums. The isometry has the matrix
of the lifted point followed by the plane twist. -/
theorem twistIntegralIsometry_exists_of_restrictedTorsor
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
  have hR :=
    L.twistInvolution_component_eq_one_of_relation D mL hmL Smoothness ReductiveGroups mM T hT relation
  obtain ⟨_, φ, _, _, e, he⟩ :=
    twistRestrictedTorsorLangPointLift D L t mM τ hmM hR
  exact ⟨φ, e, he⟩

end LocalDensityMass.BasedLattice
