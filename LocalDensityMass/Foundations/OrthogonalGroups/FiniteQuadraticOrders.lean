import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticQuotient

/-! The order criterion for full isometry groups of finite quadratic spaces in
characteristic two. See Taylor, *The Geometry of the Classical Groups*,
pp. 136 and 139–141. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.ClassicalCriteria.FiniteQuadraticOrders
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- A half-dimensional totally singular subspace;used for nonzero even rank. -/
def IsSplit (Q : QuadraticForm k V) : Prop :=
  ∃ W : Submodule k V,
    Module.finrank k W = Module.finrank k V / 2 ∧ ∀ w : W, Q w.val = 0

/-- The split/nonsplit sign, with integer values. -/
def sign (Q : QuadraticForm k V) : ℤ := by
  classical
  exact if IsSplit Q then 1 else -1

/-- Exact general characteristic-two full orthogonal order input.
Regularity means no nonzero Q-zero vector lies in the polar radical.
The even case excludes dimension0. The empty product needs no input.
The odd case includes dimension1 and has NO leading factor2. -/
def Criterion (k : Type u) [Field k] [Fintype k] [CharP k 2] : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (Q : QuadraticForm k V), Quadratic.radical Q = ⊥ →
    ((∀ r : ℕ, Module.finrank k V = 2*r+1 →
      (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
        (Nat.card k : ℤ)^(r*r)*
          ∏ j ∈ Finset.range r, ((Nat.card k : ℤ)^(2*(j+1))-1)) ∧
    (∀ r : ℕ, 0 < r → Module.finrank k V = 2*r →
      (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
        2*(Nat.card k : ℤ)^(r*(r-1))*((Nat.card k : ℤ)^r-sign Q)*
          ∏ j ∈ Finset.range (r-1), ((Nat.card k : ℤ)^(2*(j+1))-1)))
end LocalDensityMass.ClassicalCriteria.FiniteQuadraticOrders
