import LocalDensityMass.Geometry.Components.KernelComparison.ResidualComponentSequenceCore
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentInjectionSmoothnessAndCentre
import LocalDensityMass.Geometry.Residual.ResidualProductSurjectivitySmoothness

/-! The same right component map and zero composite. Scheme
surjectivity is derived from phi on the tangent-space criterion. The full component kernel
comparison is monic on exact the smoothness and center criteria; its isomorphism remains separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] sequencePiHGroup sequenceGGroup sequencePiGGroup sequencePiHFinite sequencePiHEtale
  sequencePiHAffineGroup sequencePhiHom sequenceHProjectionHom sequenceCompositeHom
  sequenceUGroup sequencePiUGroup sequenceUProjectionHom sequenceRightHom sequenceLeftHom

/-- Surjectivity of the right component scheme map follows
from same phi, never from global lifts on arbitrary tests. -/
theorem ambientComponentsToResidual_surjective_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Surjective (L.ambientComponentsToResidual D m hm).left := by
  letI := L.residualProduct_surjective_of_smoothness D m hm Smoothness
  letI := L.residualComponentProjection_surjective D
  haveI : Surjective ((L.residueComponentGroupMap D m).left ≫
      (L.ambientComponentsToResidual D m hm).left) := by
    rw [← Over.comp_left,L.ambientComponentsToResidual_triangle,Over.comp_left]
    infer_instance
  exact Surjective.of_comp (L.residueComponentGroupMap D m).left _

/-- Every scheme base change retains the right map, its surjectivity,
its group laws and the full zero composite with the left map. -/
theorem componentSequence_baseChange_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    {T : Scheme.{u}} (f : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    letI : GrpObj ((Over.pullback f).obj (L.reducedKernelComponentInvariantScheme D m hm)) := Functor.grpObjObj
    letI : GrpObj ((Over.pullback f).obj (L.componentTargetObject D m)) := Functor.grpObjObj
    letI : GrpObj ((Over.pullback f).obj (L.residualComponentObject D)) := Functor.grpObjObj
    Surjective (((Over.pullback f).map (L.ambientComponentsToResidual D m hm)).left) ∧
      IsMonHom ((Over.pullback f).map (L.ambientComponentsToResidual D m hm)) ∧
        (Over.pullback f).map (L.reducedKernelComponentsToAmbient D m hm) ≫
          (Over.pullback f).map (L.ambientComponentsToResidual D m hm) = 1 := by
  letI := L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness
  refine ⟨?_,inferInstance,?_⟩
  · exact MorphismProperty.overPullbackMap (P := @Surjective) f _ inferInstance
  · rw [← Functor.map_comp,L.componentSequence_complex,Functor.map_one]

/-- The retained comparison into the whole right component kernel
is monic by the left map. Isomorphism is a separate obligation. -/
theorem componentKernelComparison_mono_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    Mono (L.componentKernelComparison D m hm) := by
  letI := L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  refine ⟨fun {X} p q h => ?_⟩
  apply (cancel_mono (L.reducedKernelComponentsToAmbient D m hm)).mp
  rw [← L.componentKernelComparison_triangle D m hm,← Category.assoc,← Category.assoc,h]

end LocalDensityMass.BasedLattice
