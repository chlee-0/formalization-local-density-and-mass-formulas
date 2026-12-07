import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.LevelSteps
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroDeformation
import Mathlib.RingTheory.Flat.Stability

/-! The square-zero kernel comparisons at adjacent levels in Conrad B.3.5. -/

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

/-- Smoothness and flatness persist on the upper quotient, so its square-zero
kernel comparison applies to the given homomorphism on the lower quotient. -/
theorem levelKernelCobarComparisons {A R B : Type u} [CommRing A]
    [CommRing R] [HopfAlgebra A R] [Algebra.Smooth A R]
    [CommRing B] [HopfAlgebra A B] [Module.Flat A B] (J : Ideal A) :
    LevelKernelCobarComparisons (R := R) (B := B) J := by
  intro n f₀
  let S := Level J (n + 1)
  letI upperSmooth : Algebra.Smooth S (S ⊗[A] R) := Algebra.Smooth.baseChange A R S
  letI upperFlat : Module.Flat S (S ⊗[A] B) := Module.Flat.baseChange A S B
  exact ⟨kernelCobarComparison (A := S) (R := S ⊗[A] R) (B := S ⊗[A] B)
    (AdjacentIdeal J n) _ (transition_ker_square_zero J n)⟩

end LocalDensityMass.Foundations.ConradB35
