import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCoordinates
import LocalDensityMass.Geometry.Kernel.Unipotence.NilpotentSplitKernel

/-! An arbitrary-index basis of the whole kernel gives a coordinate presentation modulo the entire augmentation ideal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj Pointwise
namespace LocalDensityMass.AffineKernelCoordinates
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)]

/-- Field basis of Gamma of the whole unit kernel. No finite rank. -/
def residueBasis := Module.Free.chooseBasis k (KernelRing (k := k) B R)

/-- Every chosen whole-kernel basis vector lifts along the inclusion. -/
def residueLift (i : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) : R :=
  Classical.choose (restriction_surjective (k := k) B R (residueBasis (k := k) B R i))

theorem residueLift_spec (i : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) :
    restriction (k := k) B R (residueLift (k := k) B R i) = residueBasis (k := k) B R i :=
  Classical.choose_spec (restriction_surjective (k := k) B R (residueBasis (k := k) B R i))

/-- The same lifted family spans the full residue module. -/
theorem residue_spanning :
    Submodule.span B (Set.range (residueLift (k := k) B R)) ⊔
      augmentation (k := k) B • (⊤ : Submodule B R) = ⊤ := by
  apply top_unique
  intro r _
  let c := (residueBasis (k := k) B R).repr (restriction (k := k) B R r)
  let s := Finsupp.linearCombination k (residueLift (k := k) B R) c
  have hs : s ∈ Submodule.span B (Set.range (residueLift (k := k) B R)) := by
    change s ∈ (Submodule.span B (Set.range (residueLift (k := k) B R))).restrictScalars k
    dsimp [s]
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  have hmap : (restriction (k := k) B R).toLinearMap.comp
      (Finsupp.linearCombination k (residueLift (k := k) B R)) =
        Finsupp.linearCombination k (residueBasis (k := k) B R) := by
    ext i
    simp [residueLift_spec]
  have hsame : restriction (k := k) B R s = restriction (k := k) B R r := by
    change ((restriction (k := k) B R).toLinearMap.comp
      (Finsupp.linearCombination k (residueLift (k := k) B R))) c = _
    rw [hmap]
    exact (residueBasis (k := k) B R).linearCombination_repr _
  have hj : r - s ∈ augmentation (k := k) B • (⊤ : Submodule B R) := by
    rw [Ideal.smul_top_eq_map]
    change r - s ∈ extended (k := k) B R
    rw [← restriction_ker]
    change restriction (k := k) B R (r - s) = 0
    rw [map_sub, hsame, sub_self]
  exact Submodule.mem_sup.mpr ⟨s, hs, r - s, hj, by abel⟩

/-- In the nilpotent augmentation CASE the presentation is
surjective. No source/image flatness or presentation certificate is supplied. -/
theorem residue_presentation_surjective {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) :
    Function.Surjective (Finsupp.linearCombination B (residueLift (k := k) B R)) :=
  NilpotentSplitKernel.linearCombination_surjective _ hn _ (residue_spanning (k := k) B R)

end LocalDensityMass.AffineKernelCoordinates
