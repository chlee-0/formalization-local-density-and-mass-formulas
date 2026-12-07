import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! The unary Wall block is the retained integral reflection.
Whole point/inverse/scalar laws are obtained from coefficient equations. -/
noncomputable section
namespace LocalDensityMass.NaiveOrthogonal.Point
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)

/-- Both inverse laws make the point matrix faithful. -/
theorem matrix_injective : Function.Injective (fun p : Point H T => p.matrix) := by
  intro p q hpq
  change p.matrix=q.matrix at hpq
  apply Point.ext H hpq
  calc
    p.inverse = p.inverse*(q.matrix*q.inverse) := by rw [q.mul_inverse,Matrix.mul_one]
    _ = (p.inverse*p.matrix)*q.inverse := by rw [← hpq,Matrix.mul_assoc]
    _ = q.inverse := by rw [p.inverse_mul,Matrix.one_mul]
end LocalDensityMass.NaiveOrthogonal.Point

namespace LocalDensityMass.BasedLattice
open Matrix Module
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CharZero A] {n : ℕ} (L : BasedLattice A F n)
variable (π : A) (s : ℕ) (hπ : π ≠ 0)

/-- Coordinate point of the integral reflection. -/
def integralReflectionNaivePoint (v : L.normLattice π s) (hv : IsUnit (L.integralQValue π s v)) :
    NaiveOrthogonal.Point L.gram A :=
  NaiveOrthogonal.ofIsometry L.gram (Pi.basisFun A (Fin n)) L.h
    (by simp [h,LinearMap.BilinForm.toMatrix_basisFun])
    (L.integralReflection π s hπ v hv).toLinearEquiv
    (fun x y => L.reflectionLinear_pairing π s hπ v hv x y)

/-- Every coordinate vector has the retained integral reflection value. -/
theorem integralReflectionNaivePoint_apply (v : L.normLattice π s)
    (hv : IsUnit (L.integralQValue π s v)) (x : Fin n → A) :
    (L.integralReflectionNaivePoint π s hπ v hv).matrix*ᵥ x=L.reflectionLinear π s hπ v hv x := by
  change Matrix.toLin' (LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
    (L.integralReflection π s hπ v hv).toLinearEquiv.toLinearMap) x=_
  rw [← Matrix.toLin_eq_toLin',Matrix.toLin_toMatrix]
  rfl

/-- Both inverse matrices of the retained integral reflection agree. -/
theorem integralReflectionNaivePoint_inverse (v : L.normLattice π s)
    (hv : IsUnit (L.integralQValue π s v)) :
    (L.integralReflectionNaivePoint π s hπ v hv).inverse=
      (L.integralReflectionNaivePoint π s hπ v hv).matrix := rfl

include hπ in
/-- Source h(v)/(2 pi^s) is the image of the same normalized A-unit. -/
theorem integralReflectionNaivePoint_norm_fraction (v : L.normLattice π s)
    (hv : IsUnit (L.integralQValue π s v)) :
    ∃ u : Aˣ, L.integralQValue π s v=(u : A) ∧ L.normalizedQ π s v=algebraMap A F (u : A) := by
  have hf := L.integralQuadratic_fraction π s hπ v
  change algebraMap A F (L.integralQValue π s v)=L.normalizedQ π s v at hf
  exact ⟨hv.unit,hv.unit_spec.symm,hf.symm.trans (congrArg (algebraMap A F) hv.unit_spec.symm)⟩

end LocalDensityMass.BasedLattice
