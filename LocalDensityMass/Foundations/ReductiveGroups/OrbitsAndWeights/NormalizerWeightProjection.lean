import Mathlib.Algebra.Module.Submodule.EqLocus
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExtremalWeightComponents
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight

/-! # The normalizer transports the weight projections

The action of a rational normalizer point intertwines the projections at
corresponding weights. Compare the two linear maps on each weight space,
using the inverse-conjugation character action.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NormalizerWeightProjection

/-- An action that transports the spanning weight spaces intertwines their projections. -/
theorem projection_comp_of_weight_transport {R X V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] (W : X → Submodule R V) (p : X → V →ₗ[R] V)
    (a : V →ₗ[R] V) (w : X → X) (hw : Function.Injective w) (hspan : ⨆ i, W i = ⊤)
    (hself : ∀ i {v : V}, v ∈ W i → p i v = v)
    (hother : ∀ {i j} {v : V}, i ≠ j → v ∈ W j → p i v = 0)
    (htransport : ∀ i {v : V}, v ∈ W i → a v ∈ W (w i))
    (i : X) : (p (w i)).comp a = a.comp (p i) := by
  apply LinearMap.eqLocus_eq_top.mp
  apply top_unique
  rw [← hspan]
  refine iSup_le fun j v hv ↦ LinearMap.mem_eqLocus.mpr ?_
  change p (w i) (a v) = a (p i v)
  by_cases h : i = j
  · subst j
    rw [hself i hv, hself (w i) (htransport i hv)]
  · rw [hother (hw.ne h) (htransport j hv), hother h hv, map_zero]

open TauCeti ExtremalWeightComponents

/-- The P1c29 projection intertwines the rational normalizer action and
its action on the character group. -/
theorem projection_comp_normalizer {k H X V : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommGroup X] [AddCommGroup V] [Module k V] [Comodule k H V]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (g : BialgHom.normalizerPoints π hπ) (i : X) :
    (projection (V := V) π.toCoalgHom (BialgHom.normalizerCharacterHom π hπ g i)).comp
        (Comodule.basePointsRepresentation (H := H) V g.val) =
      (Comodule.basePointsRepresentation (H := H) V g.val).comp
        (projection (V := V) π.toCoalgHom i) := by
  letI : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict (M := V) π.toCoalgHom
  let w : X ≃* X := BialgHom.normalizerCharacterHom π hπ g
  refine projection_comp_of_weight_transport (DiagonalizableGroup.weightSpace V π.toCoalgHom)
    (projection (V := V) π.toCoalgHom) (Comodule.basePointsRepresentation (H := H) V g.val)
    w w.injective ?_ ?_ ?_ ?_ i
  · exact Comodule.iSup_weightSpace_eq_top k X V
  · intro j v hv
    exact Comodule.weightProj_of_mem hv
  · intro j l v hne hv
    exact Comodule.weightProj_of_mem_of_ne hne hv
  · intro j v hv
    exact DiagonalizableGroup.basePointsRepresentation_mem_weightSpace π g.val w
      (BialgHom.normalizerCharacterHom_comp π hπ g) hv

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NormalizerWeightProjection
