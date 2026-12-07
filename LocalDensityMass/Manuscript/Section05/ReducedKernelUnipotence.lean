import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.KernelComparison
import LocalDensityMass.Manuscript.Section05.UnipotentKernelAssembly
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! Proposition 5b via the lift of the prescribed roots-of-unity homomorphism
in Conrad B.3.5. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

open Foundations.ConradB35

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- The cyclic character algebra is free over the lift ring. Its square-zero
layers therefore have the comparisons required for Conrad B.3.5. -/
theorem reduced_kernel_kernelCobarComparisons : ReducedKernelKernelCobarComparisons.{u} := by
  intro A O R _ _ _ _ _ _ J l _
  letI upperSmooth : Algebra.Smooth O (O ⊗[A] R) := Algebra.Smooth.baseChange A R O
  exact levelKernelCobarComparisons J

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance conradKernelReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

local instance conradKernelReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- The reduced kernel of the residual product map is smooth and unipotent.
The construction uses the homomorphism lift in Conrad, B.3.5. -/
theorem reduced_kernel_smooth_unipotent :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) :=
  reducedKernel_smooth_unipotent_of_cobarComparison L D m hm reduced_kernel_kernelCobarComparisons

end LocalDensityMass.Manuscript.Section05
