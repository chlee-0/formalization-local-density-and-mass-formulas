import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicTower
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-! Conrad B.3.5, p. 292. The limit of affine points is computed by their
coordinate maps, and formal smoothness lifts points across each square-zero kernel. -/

noncomputable section

open WithConv

namespace LocalDensityMass.Foundations.ConradB35

variable {A R : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R] (J : Ideal A)

abbrev Point (A R S : Type*) [CommRing A] [CommRing R] [Algebra A R]
    [CommRing S] [Algebra A S] :=
  WithConv (R →ₐ[A] S)

def reducePoint (n : ℕ) : Point A R A →* Point A R (Level J n) :=
  AlgHom.mapValue (projection J n)

def stepPoint (n : ℕ) : Point A R (Level J (n + 1)) →* Point A R (Level J n) :=
  AlgHom.mapValue (transition J n)

/-- Compatible points over the successive quotients. -/
abbrev PointFamily (R : Type*) [CommRing R] [HopfAlgebra A R] :=
  Compatible (X := fun n => Point A R (Level J n)) (fun n g => stepPoint J n g)

@[simp]
theorem stepPoint_reducePoint (n : ℕ) (g : Point A R A) :
    stepPoint J n (reducePoint J (n + 1) g) = reducePoint J n g := by
  apply WithConv.ofConv_injective
  exact AlgHom.ext fun _ => rfl

theorem point_ext_of_reductions [IsAdicComplete J A] {g h : Point A R A}
    (he : ∀ n, reducePoint J n g = reducePoint J n h) : g = h := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro r
  exact eq_of_projection_eq J (fun n => congrArg (fun p => p.ofConv r) (he n))

private def pointCoordinateFamily
    (x : PointFamily J R) (r : R) : ScalarFamily J :=
  ⟨fun n => (x.val n).ofConv r, fun n => congrArg (fun p => p.ofConv r) (x.property n)⟩

private def completedPoint [IsAdicComplete J A]
    (x : PointFamily J R) : Point A R A :=
  toConv
    { toFun := fun r => scalarLimit J (pointCoordinateFamily J x r)
      map_zero' := eq_of_projection_eq J fun n => by
        rw [projection_scalarLimit, map_zero]
        exact map_zero (x.val n).ofConv
      map_one' := eq_of_projection_eq J fun n => by
        rw [projection_scalarLimit, map_one]
        exact map_one (x.val n).ofConv
      map_add' := fun a b => eq_of_projection_eq J fun n => by
        rw [map_add, projection_scalarLimit, projection_scalarLimit, projection_scalarLimit]
        exact map_add (x.val n).ofConv a b
      map_mul' := fun a b => eq_of_projection_eq J fun n => by
        rw [map_mul, projection_scalarLimit, projection_scalarLimit, projection_scalarLimit]
        exact map_mul (x.val n).ofConv a b
      commutes' := fun a => eq_of_projection_eq J fun n => by
        rw [projection_scalarLimit]
        exact (x.val n).ofConv.commutes a }

private theorem reducePoint_completedPoint [IsAdicComplete J A]
    (x : PointFamily J R) (n : ℕ) :
    reducePoint J n (completedPoint J x) = x.val n := by
  apply WithConv.ofConv_injective
  exact AlgHom.ext fun r => projection_scalarLimit J (pointCoordinateFamily J x r) n

/-- The natural point map (G(A) → \varprojlim G(A_n)) is an equivalence. -/
def adicPointLimit [IsAdicComplete J A] :
    Point A R A ≃ PointFamily J R where
  toFun g := ⟨fun n => reducePoint J n g, fun n => stepPoint_reducePoint J n g⟩
  invFun := completedPoint J
  left_inv g := point_ext_of_reductions J fun n => reducePoint_completedPoint J _ n
  right_inv x := Subtype.ext (funext (reducePoint_completedPoint J x))

theorem transition_ker_square_zero (n : ℕ) :
    RingHom.ker (transition J n).toRingHom ^ 2 = ⊥ := by
  change RingHom.ker (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : J ^ (n + 1 + 1) ≤ J ^ (n + 1))) ^ 2 = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
  apply (Ideal.map_eq_bot_iff_le_ker _).mpr
  rw [Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by omega)

/-- Smoothness supplies lifts for the successive quotient map on points. -/
theorem stepPoint_surjective [Algebra.FormallySmooth A R] (n : ℕ) :
    Function.Surjective (stepPoint (R := R) J n) := by
  intro g
  have hsurj : Function.Surjective (transition J n) :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  have hnil : IsNilpotent (RingHom.ker (transition J n).toRingHom) :=
    ⟨2, transition_ker_square_zero J n⟩
  refine ⟨toConv (Algebra.FormallySmooth.liftOfSurjective g.ofConv (transition J n) hsurj hnil), ?_⟩
  apply WithConv.ofConv_injective
  exact Algebra.FormallySmooth.comp_liftOfSurjective g.ofConv (transition J n) hsurj hnil

end LocalDensityMass.Foundations.ConradB35
