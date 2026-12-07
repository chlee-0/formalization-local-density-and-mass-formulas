import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitStages

/-! The existence and conjugacy assertions of Conrad B.3.5 for `D_A(M)`. -/

noncomputable section

open WithConv

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R M : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [Algebra.Smooth A R] [CommGroup M] [Group.FG M] (J : Ideal A)
  [IsNoetherianRing A] [IsAdicComplete J A]

/-- The lift is a homomorphism on the entire diagonalizable group. -/
theorem split_exists
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := MonoidAlgebra A M) J)
    (f₀ : StageHom (R := R) (M := M) J 0) :
    ∃ f : R →ₐc[A] MonoidAlgebra A M, reduceHom J 0 f = f₀ :=
  of_inputs_split_exists J (liftStep J comparison_of_upstream) f₀

/-- Over a complete local ring take `J` to be its maximal ideal. The conjugating
point belongs to the kernel of reduction to the closed fibre. -/
theorem split_conjugate
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := MonoidAlgebra A M) J)
    (f g : R →ₐc[A] MonoidAlgebra A M) (h : reduceHom J 0 f = reduceHom J 0 g) :
    ∃ c : Point A R A, reducePoint J 0 c = 1 ∧
      conjugateCoordinates c f.toAlgHom = toConv g.toAlgHom :=
  of_inputs_split_conjugate J (stepTransitivity J comparison_of_upstream) f g h

end LocalDensityMass.Foundations.ConradB35
