import LocalDensityMass.Invariants.AuxiliaryPlaneTwistComponent
import LocalDensityMass.Invariants.HyperbolicOrderedKernelExtension

/-! The successive extensions in `lem:auxiliary-plane-twist` use the ordered
reduced-kernel map, its inclusion triangle, and its group law. -/

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice IsLocalRing

universe u

section Ordered

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The ordered reduced-kernel extension at any two terminal stages. -/
theorem twistOrderedKernelExtension : TwistOrderedKernelExtension L D := by
  unfold TwistOrderedKernelExtension
  intro k t i j hi hj
  exact ⟨hyperbolicFamily_reducedKernelExtension D L t i j hi hj,
    hyperbolicFamily_reducedKernelExtension_inclusion D L t i j hi hj,
    hyperbolicFamily_reducedKernelExtension_isMonHom D L t i j hi hj⟩

/-- The successive extension carries each label to the corresponding
label of the extended lattice. -/
theorem orderedTwistPlaneLabels_of_tangentSmoothness
    {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)
    (hi : L.geometricDilatationStage_identityDefect D 0 ≤ i)
    (hj : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ j)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    type_of% (orderedTwistPlaneLabels L D t i j hi hj Smoothness ReductiveGroups
      (twistOrderedKernelExtension L D)) :=
  orderedTwistPlaneLabels L D t i j hi hj Smoothness ReductiveGroups (twistOrderedKernelExtension L D)

end Ordered

/-- The twist involution has component one whenever the labels satisfy the given product relation. -/
theorem twistInvolution_component_eq_one_of_relation :
    type_of% @BasedLattice.twistInvolution_component_eq_one_of_relation.{u} := by
  intro A F κ _ _ _ _ _ _ _ _ _ _ _ n L D mL hmL Smoothness ReductiveGroups
  exact scheme_twistInvolution_component_eq_one_of_relation
    L D mL hmL Smoothness ReductiveGroups (twistOrderedKernelExtension L D)

end LocalDensityMass.Manuscript.Section07
