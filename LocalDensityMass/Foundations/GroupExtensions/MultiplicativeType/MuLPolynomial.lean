import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IntegralMuScheme
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot

/-! The polynomial algebra for the split odd-prime lift is the coordinate algebra of
`D(Z/l)`. TauCeti supplies `RootsOfUnityGroup.adjoinRootEquiv` and the formula
on the generator (Apache-2.0,
`Algebra/AlgebraicGroup/RootsOfUnity/AdjoinRoot.lean`). The two comparisons
below use the polynomial counit and comultiplication already in
`PolynomialCyclicSplit`. They hold over any commutative base ring.
-/

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

open PolynomialCyclicSplit

universe u

noncomputable section

variable {A : Type u} [CommRing A] (l : ℕ)

/-- The polynomial quotient is the group algebra on the cyclic character group. -/
abbrev muPolynomialEquiv [NeZero l] :
    coordinate (O := A) l ≃ₐ[A] MonoidAlgebra A (Multiplicative (ZMod l)) :=
  TauCeti.RootsOfUnityGroup.adjoinRootEquiv l

variable [NeZero l]

/-- The universal root corresponds to the standard character `1 : ZMod l`. -/
theorem muPolynomialEquiv_root :
    muPolynomialEquiv l (AdjoinRoot.root (polynomial (O := A) l)) =
      MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator l) 1 :=
  TauCeti.RootsOfUnityGroup.adjoinRootEquiv_root l

/-- On the whole quotient, the counit sends the universal root to one. -/
theorem muPolynomialEquiv_counit :
    (Bialgebra.counitAlgHom A (MonoidAlgebra A (Multiplicative (ZMod l)))).comp
        (muPolynomialEquiv l).toAlgHom = counit (O := A) l := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, muPolynomialEquiv_root,
    counit, AdjoinRoot.liftAlgHom_root, Bialgebra.counitAlgHom_apply] <;>
    exact (MonoidAlgebra.isGroupLikeElem_single_one
    (R := A) (A := A) (TauCeti.RootsOfUnityGroup.generator l)).counit_eq_one

/-- On the whole quotient, the comultiplication sends the root to its tensor square. -/
theorem muPolynomialEquiv_comultiplication :
    (Bialgebra.comulAlgHom A (MonoidAlgebra A (Multiplicative (ZMod l)))).comp
        (muPolynomialEquiv l).toAlgHom =
      (Algebra.TensorProduct.map (muPolynomialEquiv l).toAlgHom
        (muPolynomialEquiv l).toAlgHom).comp (comultiplication (O := A) l) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, comultiplication, AdjoinRoot.liftAlgHom_root,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, muPolynomialEquiv_root,
    Bialgebra.comulAlgHom_apply] <;>
    exact (MonoidAlgebra.isGroupLikeElem_single_one
    (R := A) (A := A) (TauCeti.RootsOfUnityGroup.generator l)).comul_eq_tmul_self

end

end LocalDensityMass.Foundations.ConradB35
