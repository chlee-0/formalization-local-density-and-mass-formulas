import LocalDensityMass.Foundations.HopfAlgebras.CoactionInvariantDescent

noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V T : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [CommRing T] [Algebra k T]
  {N : ℕ} (b : Basis (Fin N) k V)

/-- The full coefficient contraction agrees with the scalar tensor basis. -/
theorem evaluated_coefficient (p : R →ₐ[k] T) (z : V ⊗[k] R) (i : Fin N) :
    (b.baseChange T).repr
      ((TensorProduct.comm k V T) (TensorProduct.map LinearMap.id p.toLinearMap z)) i =
        p (coefficient (b.coord i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul v r => simp [coefficient,Basis.baseChange_repr_tmul]
end LocalDensityMass.CoactionInvariants
