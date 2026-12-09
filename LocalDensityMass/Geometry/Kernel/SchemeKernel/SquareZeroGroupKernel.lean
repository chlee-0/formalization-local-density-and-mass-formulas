import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Whole affine group coordinates linearize the infinitesimal unit
kernel. Square-zero ideals killed by2 give exponent2, without receiving
flatness/reducedness or an naive matrix detection premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.SquareZeroGroupKernel
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  {C : Type u} [CommRing C] [Algebra A C]

omit [GrpObj (affine (A := A) R)] in
/-- The entire tensor comparison kills both infinitesimal coefficient factors. -/
theorem tensor_linearization (I : Ideal C) (hI : I ^ 2 = ⊥)
    (f e : R →ₐ[A] C) (h : (Ideal.Quotient.mkₐ A I).comp f = (Ideal.Quotient.mkₐ A I).comp e)
    (s : R ⊗[A] R) :
    Algebra.TensorProduct.lift f f (fun _ _ => Commute.all _ _) s =
      Algebra.TensorProduct.lift f e (fun _ _ => Commute.all _ _) s +
      Algebra.TensorProduct.lift e f (fun _ _ => Commute.all _ _) s -
      Algebra.TensorProduct.lift e e (fun _ _ => Commute.all _ _) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]; ring
  | add s t hs ht => simp only [map_add]; rw [hs,ht]; ring
  | tmul r t =>
    have hr : f r - e r ∈ I := Ideal.Quotient.eq.mp (AlgHom.congr_fun h r)
    have ht : f t - e t ∈ I := Ideal.Quotient.eq.mp (AlgHom.congr_fun h t)
    have hz : (f r - e r) * (f t - e t) = 0 := by
      have hh := Ideal.mul_mem_mul hr ht
      rw [← pow_two,hI,Ideal.mem_bot] at hh
      exact hh
    simp only [Algebra.TensorProduct.lift_tmul]
    linear_combination hz

/-- Whole multiplication/counits give every coordinate of p*p. -/
theorem coordinates_square (I : Ideal C) (hI : I ^ 2 = ⊥)
    (p : affine (A := A) C ⟶ affine (A := A) R)
    (hp : pointsMap R (Ideal.Quotient.mkₐ A I) p = 1) (r : R) :
    coordinates R (p * p) r = coordinates R p r + coordinates R p r - coordinates R (1 : affine (A := A) C ⟶ affine (A := A) R) r := by
  let e := coordinates R (1 : affine (A := A) C ⟶ affine (A := A) R)
  have he : (Ideal.Quotient.mkₐ A I).comp (coordinates R p) = (Ideal.Quotient.mkₐ A I).comp e := by
    have h := congrArg (coordinates R) hp
    rw [← (pointsMap R (Ideal.Quotient.mkₐ A I)).map_one] at h
    simpa only [pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp] using h
  have ht := tensor_linearization R I hI (coordinates R p) e he (comultiplication (A := A) R r)
  have hmul := coordinates_mul R p p
  have hleft := coordinates_mul R p (1 : affine (A := A) C ⟶ affine (A := A) R)
  have hright := coordinates_mul R (1 : affine (A := A) C ⟶ affine (A := A) R) p
  have hone := coordinates_mul R (1 : affine (A := A) C ⟶ affine (A := A) R) 1
  simp only [mul_one,one_mul] at hleft hright hone
  have hl : Algebra.TensorProduct.lift (coordinates R p) e (fun _ _ => Commute.all _ _)
      (comultiplication (A := A) R r) = coordinates R p r :=
    (AlgHom.congr_fun hleft r).symm
  have hr : Algebra.TensorProduct.lift e (coordinates R p) (fun _ _ => Commute.all _ _)
      (comultiplication (A := A) R r) = coordinates R p r :=
    (AlgHom.congr_fun hright r).symm
  have ho : Algebra.TensorProduct.lift e e (fun _ _ => Commute.all _ _)
      (comultiplication (A := A) R r) = e r :=
    (AlgHom.congr_fun hone r).symm
  rw [hl,hr,ho] at ht
  rw [hmul]
  exact ht

/-- Same all-coordinate unit kernel has exponent2 when2 annihilates I. -/
theorem square_eq_one (I : Ideal C) (hI : I ^ 2 = ⊥)
    (h2 : ∀ a ∈ I, (2 : C) * a = 0)
    (p : affine (A := A) C ⟶ affine (A := A) R)
    (hp : pointsMap R (Ideal.Quotient.mkₐ A I) p = 1) : p ^ 2 = 1 := by
  apply (coordinatesEquiv R).injective
  apply AlgHom.ext
  intro r
  have hh := congrArg (fun q => coordinates R q r) hp
  rw [← (pointsMap R (Ideal.Quotient.mkₐ A I)).map_one] at hh
  simp only [pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp,AlgHom.comp_apply] at hh
  have hm := Ideal.Quotient.eq.mp hh
  have hz := h2 _ hm
  change coordinates R (p ^ 2) r = coordinates R (1 : affine (A := A) C ⟶ affine (A := A) R) r
  rw [pow_two,coordinates_square R I hI p hp]
  linear_combination hz
end LocalDensityMass.SquareZeroGroupKernel
