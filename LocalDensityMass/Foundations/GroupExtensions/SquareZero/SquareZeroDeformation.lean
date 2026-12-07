import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelDegreeZero
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelDegreeOne
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelDegreeTwo
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroConjugacy
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroObstruction

/-! The square-zero kernel comparison and its consequences in Conrad B.2.6. -/

open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [Algebra.Smooth A R]
  (J : Ideal A) (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B)

/-- The Lie cochains identify with the whole reduction kernels on the universal tests,
and the cobar differentials agree with the alternating point evaluations. -/
def kernelCobarComparison [Module.Flat A B] (hJ : J ^ 2 = ⊥) : KernelCobarComparison J f₀ where
  e0 := kernelCochainEquiv0 J hJ
  e1 := kernelCochainEquiv1 J hJ
  e2 := kernelCochainEquiv2 J hJ
  e3 := kernelCochainEquiv3 J hJ
  d0 := kernelCochainD0 J f₀ hJ
  d1 := kernelCochainD1 J f₀ hJ
  d2 := kernelCochainD2 J f₀ hJ

/-- Conrad B.2.6 with vanishing degree-two Hochschild cohomology. -/
theorem squareZeroLift [Module.Flat A B] (hJ : J ^ 2 = ⊥)
    (h2 : ∀ c, squareZeroD2 J f₀ c = 0 → ∃ m, squareZeroD1 J f₀ m = c) :
    ∃ g : R →ₐc[A] B, AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) =
      toConv (specialMap J f₀) :=
  squareZeroLift_of_twoCocycle_exact (kernelCobarComparison J f₀ hJ) hJ h2

/-- Conrad B.2.6 with vanishing degree-one Hochschild cohomology. -/
theorem squareZeroConjugate [Module.Flat A B] (hJ : J ^ 2 = ⊥)
    (h1 : ∀ m, squareZeroD1 J f₀ m = 0 → ∃ t, squareZeroD0 J f₀ t = m)
    (f g : R →ₐc[A] B)
    (hf : AlgHom.mapValue (reduceAlg J) (toConv f.toAlgHom) = toConv (specialMap J f₀))
    (hg : AlgHom.mapValue (reduceAlg J) (toConv g.toAlgHom) = toConv (specialMap J f₀)) :
    ∃ s : FibreKernel J R A, toConv g.toAlgHom =
      constantPoint s.val * toConv f.toAlgHom * (constantPoint s.val)⁻¹ :=
  squareZeroConjugate_of_cocycle_exact (kernelCobarComparison J f₀ hJ) hJ h1 f g hf hg

end
end LocalDensityMass.Foundations.ConradB35
