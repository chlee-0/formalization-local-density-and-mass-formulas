import LocalDensityMass.Geometry.Smoothening.AffineHopf

/-! The group-like division step in Milne12.18(b)->(c),on the same affine group coordinate algebra. No finite type,field,reducedness,commutativity
of the group, or multiplicative-type certificate is needed for this step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineSkewPrimitiveNormalization
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
variable (a : R)
variable (ha : comultiplication (A := k) R a = a ⊗ₜ[k] a)
variable (hε : counit (A := k) R a = 1)

include ha hε in
/-- The left antipode equation makes a normalized group-like a unit. -/
theorem inverse_mul : coinverse (A := k) R a * a = 1 := by
  have h := AlgHom.congr_fun (AffineHopf.left_antipode (k := k) R) a
  simpa only [AlgHom.comp_apply,ha,Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,
    hε,map_one] using h

include ha hε in
theorem mul_inverse : a * coinverse (A := k) R a = 1 := by
  rw [mul_comm]
  exact inverse_mul R a ha hε

/-- Inverse, not an assumed inverse or localization certificate. -/
def groupLikeUnit : Rˣ where
  val := a
  inv := coinverse (A := k) R a
  val_inv := mul_inverse R a ha hε
  inv_val := inverse_mul R a ha hε

include ha hε in
/-- The entire coproduct of the constructed inverse. -/
theorem inverse_comul : comultiplication (A := k) R (coinverse (A := k) R a) =
    coinverse (A := k) R a ⊗ₜ[k] coinverse (A := k) R a := by
  let c := coinverse (A := k) R a
  have hc : c * a = 1 := inverse_mul R a ha hε
  have hd : (a ⊗ₜ[k] a) * comultiplication (A := k) R c = 1 := by
    rw [← ha,← map_mul,mul_inverse R a ha hε,map_one]
  calc
    comultiplication (A := k) R c =
        ((c ⊗ₜ[k] c) * (a ⊗ₜ[k] a)) * comultiplication (A := k) R c := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,hc,← Algebra.TensorProduct.one_def,one_mul]
    _ = c ⊗ₜ[k] c := by rw [mul_assoc,hd,mul_one]

include ha hε in
theorem inverse_counit : counit (A := k) R (coinverse (A := k) R a) = 1 := by
  have h := congrArg (counit (A := k) R) (inverse_mul R a ha hε)
  simpa only [map_mul,hε,mul_one,map_one] using h

include ha hε in
/-- B/a has the entire primitive coproduct, no division by an integer. -/
theorem normalized_comul (b : R)
    (hb : comultiplication (A := k) R b = a ⊗ₜ[k] b + b ⊗ₜ[k] a) :
    comultiplication (A := k) R (b * coinverse (A := k) R a) =
      1 ⊗ₜ[k] (b * coinverse (A := k) R a) +
        (b * coinverse (A := k) R a) ⊗ₜ[k] 1 := by
  rw [map_mul,hb,inverse_comul R a ha hε,add_mul,
    Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    mul_inverse R a ha hε]

include ha hε in
/-- Primitive for precisely the Hopf structure extracted from THIS group. -/
theorem normalized_primitive (b : R)
    (hb : comultiplication (A := k) R b = a ⊗ₜ[k] b + b ⊗ₜ[k] a) :
    letI := AffineHopf.hopf (k := k) R
    Bialgebra.IsPrimitiveElem k (b * coinverse (A := k) R a) := by
  letI := AffineHopf.hopf (k := k) R
  exact (AffineHopf.primitive_iff R _).mpr (normalized_comul R a ha hε b hb)

include ha hε in
/-- The skew primitive is recovered,including zero receiving rings. -/
theorem recover (b : R) : (b * coinverse (A := k) R a) * a = b := by
  rw [mul_assoc,inverse_mul R a ha hε,mul_one]

include ha hε in
theorem normalized_ne_zero (b : R) (hb : b ≠ 0) :
    b * coinverse (A := k) R a ≠ 0 := by
  intro h
  apply hb
  rw [← recover R a ha hε b,h,zero_mul]

include ha hε in
/-- No nonzero normalized skew primitive survives if THIS P(R) is zero. -/
theorem skew_eq_zero (hP : letI := AffineHopf.hopf (k := k) R
    ∀ r : R, Bialgebra.IsPrimitiveElem k r → r = 0) (b : R)
    (hb : comultiplication (A := k) R b = a ⊗ₜ[k] b + b ⊗ₜ[k] a) : b = 0 := by
  have hz := hP (b * coinverse (A := k) R a) (normalized_primitive R a ha hε b hb)
  rw [← recover R a ha hε b,hz,zero_mul]

end LocalDensityMass.AffineSkewPrimitiveNormalization
