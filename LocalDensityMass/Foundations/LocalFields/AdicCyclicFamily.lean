import LocalDensityMass.Foundations.FiniteGroups.SquareZeroCyclicLift
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AdicSquareZeroKernel

/-! One compatible family of whole group points. Each successor is
chosen from the proved order-preserving lift, rather than exchanging quantifiers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.AdicCyclicFamily
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  [Algebra.FormallySmooth A R]
  {O : Type u} [CommRing O] [Algebra A O]
  (J : Ideal O) (h2 : (2 : O) ∈ J) (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)

def OrderedPoint (n : ℕ) :=
  {p : affine (A := A) (O ⧸ J ^ (n + 1)) ⟶ affine (A := A) R // orderOf p = l}

include h2 hl hne

/-- The chosen successor retains its full old reduction, not just matrices. -/
theorem successor_exists (n : ℕ) (p : OrderedPoint (A := A) R J l n) :
    ∃ q : affine (A := A) (O ⧸ J ^ (n + 1 + 1)) ⟶ affine (A := A) R,
      pointsMap R (AdicSquareZeroKernel.transitionAlgebra (A := A) J (n + 1)) q = p.val ∧
      q ^ l = 1 ∧ orderOf q = l := by
  let ρ := AdicSquareZeroKernel.transitionAlgebra (A := A) J (n + 1)
  have hk : RingHom.ker ρ.toRingHom = AdicSquareZeroKernel.stepIdeal J (n + 1) :=
    AdicSquareZeroKernel.kernel_eq J (n + 1)
  have hs : (RingHom.ker ρ.toRingHom) ^ 2 = ⊥ :=
    hk ▸ AdicSquareZeroKernel.square_zero J (n + 1) (by omega)
  have ht : ∀ a ∈ RingHom.ker ρ.toRingHom, (2 : O ⧸ J ^ (n + 1 + 1)) * a = 0 := by
    rw [hk]
    exact AdicSquareZeroKernel.two_annihilates J (n + 1) h2
  exact SquareZeroCyclicLift.exists_prime_order_lift_of_surjective R ρ
    (AdicSquareZeroKernel.transition_surjective J (n + 1)) hs ht l hl hne p.val p.property

def next (n : ℕ) (p : OrderedPoint (A := A) R J l n) : OrderedPoint (A := A) R J l (n + 1) :=
  ⟨Classical.choose (successor_exists R J h2 l hl hne n p),
    (Classical.choose_spec (successor_exists R J h2 l hl hne n p)).2.2⟩

theorem next_reduction (n : ℕ) (p : OrderedPoint (A := A) R J l n) :
    pointsMap R (AdicSquareZeroKernel.transitionAlgebra (A := A) J (n + 1))
      (next R J h2 l hl hne n p).val = p.val := by
  exact (Classical.choose_spec (successor_exists R J h2 l hl hne n p)).1

variable (x : OrderedPoint (A := A) R J l 0)

def family : (n : ℕ) → OrderedPoint (A := A) R J l n
  | 0 => x
  | n + 1 => next R J h2 l hl hne n (family n)

theorem family_zero : family R J h2 l hl hne x 0 = x := rfl

theorem family_successor (n : ℕ) :
    pointsMap R (AdicSquareZeroKernel.transitionAlgebra (A := A) J (n + 1))
      (family R J h2 l hl hne x (n + 1)).val = (family R J h2 l hl hne x n).val :=
  next_reduction R J h2 l hl hne n _

/-- Every quotient, including the zero quotient, has its full coordinate map. -/
def coefficients : (n : ℕ) → R →ₐ[A] O ⧸ J ^ n
  | 0 => (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (show 0 ≤ 1 by omega))).comp
      (coordinates R x.val)
  | n + 1 => coordinates R (family R J h2 l hl hne x n).val

theorem coefficients_successor (n : ℕ) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ n))).comp
      (coefficients R J h2 l hl hne x (n + 1)) = coefficients R J h2 l hl hne x n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrArg (coordinates R) (family_successor R J h2 l hl hne x n)
    change (AdicSquareZeroKernel.transitionAlgebra (A := A) J (n + 1)).comp
      (coordinates R (family R J h2 l hl hne x (n + 1)).val) =
        coordinates R (family R J h2 l hl hne x n).val
    simpa only [pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp] using h

/-- Successor compatibility gives all canonical power projections. -/
theorem coefficients_compatible {a b : ℕ} (hab : a ≤ b) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hab)).comp
      (coefficients R J h2 l hl hne x b) = coefficients R J h2 l hl hne x a := by
  induction b, hab using Nat.le_induction with
  | base =>
    ext r
    change Ideal.Quotient.factor (le_refl (J ^ a)) _ = _
    rw [Ideal.Quotient.factor_eq]
    rfl
  | succ b hab ih =>
    rw [show Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ_of_le hab)) =
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hab)).comp
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ b))) from
      (Ideal.Quotient.factorₐ_comp A _ _).symm,
      AlgHom.comp_assoc, coefficients_successor, ih]

theorem coefficients_positive_order (n : ℕ) :
    orderOf (affineMap (coefficients R J h2 l hl hne x (n + 1))) = l := by
  rw [coefficients,affineMap_coordinates]
  exact (family R J h2 l hl hne x n).property
end LocalDensityMass.AdicCyclicFamily
