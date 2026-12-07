import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.CobarComparison
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.StageMaps
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroObstruction
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroConjugacy

/-! Corollary B.2.6 with the obstructions removed by Remark B.2.4. -/

noncomputable section

open WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {S R B : Type u} [CommRing S] [CommRing R] [HopfAlgebra S R]
  [CommRing B] [HopfAlgebra S B]

/-- Scalar extension to the quotient is precisely the special-fibre condition
on affine coordinates used by B.2.6. -/
theorem scalarHom_eq_iff_specialMap (I : Ideal S) (f : R →ₐc[S] B)
    (f₀ : Fibre I R →ₐc[S ⧸ I] Fibre I B) :
    scalarHom f = f₀ ↔
      AlgHom.mapValue (reduceAlg I) (toConv f.toAlgHom) = toConv (specialMap I f₀) := by
  constructor
  · rintro rfl
    apply ofConv_injective
    exact restrictScalarHom_scalarHom f |>.symm
  · intro h
    apply restrictScalarHom_injective
    rw [restrictScalarHom_scalarHom]
    exact congrArg WithConv.ofConv h

variable [Algebra.Smooth S R] {I : Ideal S}
  {f₀ : Fibre I R →ₐc[S ⧸ I] Fibre I B}

/-- Surjectivity on homomorphisms across a square-zero ideal. -/
theorem squareZero_scalarHom_lift (hI : I ^ 2 = ⊥)
    (hB : IsMultiplicativeType (CommHopfAlgCat.of (S ⧸ I) (Fibre I B)))
    (comparison_of_upstream : KernelCobarComparison I f₀) :
    ∃ f : R →ₐc[S] B, scalarHom f = f₀ := by
  obtain ⟨f, hf⟩ := squareZeroLift_of_twoCocycle_exact comparison_of_upstream hI
    (fun z hz => squareZero_twoCoboundary f₀ hB z hz)
  exact ⟨f, (scalarHom_eq_iff_specialMap I f f₀).mpr hf⟩

/-- Kernel conjugacy on a fibre of homomorphisms across a square-zero ideal. -/
theorem squareZero_scalarHom_conjugate (hI : I ^ 2 = ⊥)
    (hB : IsMultiplicativeType (CommHopfAlgCat.of (S ⧸ I) (Fibre I B)))
    (comparison_of_upstream : KernelCobarComparison I f₀)
    (f g : R →ₐc[S] B) (hf : scalarHom f = f₀) (hg : scalarHom g = f₀) :
    ∃ s : FibreKernel I R S, toConv g.toAlgHom =
      constantPoint s.val * toConv f.toAlgHom * (constantPoint s.val)⁻¹ :=
  squareZeroConjugate_of_cocycle_exact comparison_of_upstream hI
    (fun z hz => squareZero_oneCoboundary f₀ hB z hz) f g
    ((scalarHom_eq_iff_specialMap I f f₀).mp hf) ((scalarHom_eq_iff_specialMap I g f₀).mp hg)

end LocalDensityMass.Foundations.ConradB35
