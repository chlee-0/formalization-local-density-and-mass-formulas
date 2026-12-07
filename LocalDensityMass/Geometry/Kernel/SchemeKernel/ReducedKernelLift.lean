import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelAdicHomFamily
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelMuMorphism

/-! Conrad, Corollary B.3.5, in the split odd-prime case.
Completeness and smoothness of the affine target give a lift of the
prescribed split μ_l homomorphism with the whole reduction square. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction PolynomialCyclicSplit

variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  {O E : Type u} [CommRing O] [Nontrivial O] [CommRing E] [Nontrivial E]
  [Algebra A O] [Algebra A E]
  (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  (ρ : O →ₐ[A] E)
  (haE : (ρ a)^l = 1)
  (huE : ∀ i j : Fin l, i ≠ j → IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)))

theorem reduced_kernelmu_scalar_of_label_reduction
    (f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O)
    (f₀ : scheme (O := E) l ⟶ IntegralCyclicScheme.target (A := A) R E)
    (h : ∀ c, pointsMap R ρ (reducedKernelmuEval l a ha hu R f c) =
      reducedKernelmuEval l (ρ a) haE huE R f₀ c) :
    (scalarMap l ρ.toRingHom).comp (splitMuCoordinates R l f) =
      splitMuCoordinates R l f₀ := by
  apply RingHom.ext
  intro r
  apply (labelledSplitting l (ρ a) haE huE).injective
  funext c
  rcases c with ⟨c⟩
  change labelledSplitting l (ρ a) haE huE
      (scalarMap l ρ.toRingHom (splitMuCoordinates R l f r)) ⟨c⟩ =
    labelledSplitting l (ρ a) haE huE (splitMuCoordinates R l f₀ r) ⟨c⟩
  have hh : ρ (coordinates R (reducedKernelmuEval l a ha hu R f c) r) =
      coordinates R (reducedKernelmuEval l (ρ a) haE huE R f₀ c) r := by
    have hh := congrArg (fun p => coordinates R p r) (h c)
    simpa only [pointsMap, MonoidHom.coe_mk, OneHom.coe_mk,
      coordinates_comp, AlgHom.comp_apply] using hh
  calc
    _ = ρ (labelledSplitting l a ha hu (splitMuCoordinates R l f r) ⟨c⟩) :=
      (labelledSplitting_scalar l a ha hu ρ.toRingHom (splitMuCoordinates R l f r) ⟨c⟩).symm
    _ = ρ (coordinates R (reducedKernelmuEval l a ha hu R f c) r) :=
      congrArg (fun v : O => ρ v) (reduced_kernelmu_eval_coordinates l a ha hu R f c r).symm
    _ = coordinates R (reducedKernelmuEval l (ρ a) haE huE R f₀ c) r := hh
    _ = _ := reduced_kernelmu_eval_coordinates l (ρ a) haE huE R f₀ c r

/-- Lift the entire prescribed homomorphism before evaluating at any root. -/
theorem reduced_kernelconrad_b35_split [Algebra.FormallySmooth A R]
    (hl : l.Prime) (hne : l ≠ 2) (hρ : Function.Surjective ρ)
    [IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (hTwo : (2 : O) ∈ RingHom.ker ρ.toRingHom)
    (f₀ : scheme (O := E) l ⟶ IntegralCyclicScheme.target (A := A) R E)
    (hf₀ : letI := schemeGroup l (ρ a) haE huE
           letI := IntegralCyclicScheme.targetGroup (A := A) R E
           IsMonHom f₀) :
    ∃ f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O,
      (letI := schemeGroup l a ha hu
       letI := IntegralCyclicScheme.targetGroup (A := A) R O
       IsMonHom f) ∧
      (scalarMap l ρ.toRingHom).comp (splitMuCoordinates R l f) =
        splitMuCoordinates R l f₀ ∧
      ∀ c, pointsMap R ρ (reducedKernelmuEval l a ha hu R f c) =
        reducedKernelmuEval l (ρ a) haE huE R f₀ c := by
  let χ := reducedKernelmuEvalHom l (ρ a) haE huE R f₀ hf₀
  obtain ⟨ψ, hψ⟩ := reduced_kernellift_cyclicHom R l hl hne ρ hρ hTwo χ
  let f := reducedKernelmuMorphism R O l ψ a ha hu
  have hred (c : Multiplicative (ZMod l)) : pointsMap R ρ (reducedKernelmuEval l a ha hu R f c) =
      reducedKernelmuEval l (ρ a) haE huE R f₀ c := by
    rw [reduced_kernelmu_morphism_evaluation]
    exact congrArg (fun z : Multiplicative (ZMod l) →*
      (affine (A := A) E ⟶ affine (A := A) R) => z c) hψ
  exact ⟨f, reduced_kernelmu_morphism_isMonHom R O l ψ a ha hu,
    reduced_kernelmu_scalar_of_label_reduction R l a ha hu ρ haE huE f f₀ hred, hred⟩

end LocalDensityMass.Manuscript.Section05
