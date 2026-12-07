import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerBorelContainment
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison

/-! # Centralizer containment in Borel subgroups in characteristic two (Milne 17.29) (background for Milne 17.61(a))

Apply `centralizer_le_of_isBorel_of_solvable_of_torusConjugacy` with
`BorelTorusComparison.hI2_of_charTwo`.

* `centralizer_le_of_isBorel_charTwo`: for `K` algebraically closed of characteristic two, `G = Spec L`
 smooth and geometrically connected, and `π` surjective with maximal-torus kernel `T`, the whole
 centralizer `C_G(T)` lies in every Borel subgroup `B` containing `T` (`B ≤ T` implies
 `B ≤ centralizerHopfIdeal π`), CONDITIONAL only on `hS` (Milne 17.28: the whole centralizer
 quotient is geometrically solvable). The one-Borel conjugacy premise is supplied by `BorelTorusComparison.hI2_of_charTwo`. -/

open CategoryTheory WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralizerBorelCharTwo

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharP K 2]

/-- Milne 17.29 in characteristic two, assuming geometric solvability of the centralizer. -/
theorem centralizer_le_of_isBorel_charTwo
    (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hS : geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj)
    {B : HopfIdeal K L} (hB : HopfIdeal.IsBorelOverAlgClosed K L B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ) :
    B ≤ BialgHom.centralizerHopfIdeal π :=
  centralizer_le_of_isBorel_of_solvable_of_torusConjugacy L hL π hπ hT hS
    (BorelTorusComparison.hI2_of_charTwo L) hB hBT

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralizerBorelCharTwo
