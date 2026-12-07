import LocalDensityMass.Geometry.Smoothening.IntegralLieCurve
import Mathlib.Algebra.DualNumber

/-! Evaluations of the smooth Wall curve. -/
noncomputable section
open TrivSqZeroExt
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (v w : L.normLattice D.uniformizer i)
local notation "Sᶜ" => L.lieCurveRing D i v w
local notation "Cᶜ" => L.lieCurvePolynomial D i v w

private theorem originalCurve_detZero : (Polynomial.aeval (0:A)) Cᶜ.det = 1 := by
  let f : Polynomial A →ₐ[A] A := Polynomial.aeval (0:A)
  have he : Cᶜ.map f.toRingHom = (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) A) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [f,lieCurvePolynomial,lieCurveBlock,Matrix.smul_apply,smul_eq_mul]
  have hd := f.toRingHom.map_det Cᶜ
  change f.toRingHom Cᶜ.det = 1
  rw [hd]
  change (Cᶜ.map f.toRingHom).det = 1
  rw [he]
  norm_num [Matrix.det_fin_two]

/-- The source localization contains the point t=0. -/
def lieCurveEvalZero : Sᶜ →ₐ[A] A :=
  IsLocalization.Away.liftAlgHom (f := Polynomial.aeval (0:A)) Cᶜ.det
    (by rw [L.originalCurve_detZero D i v w]; exact isUnit_one)

/-- All polynomial coefficients retain the evaluation at0. -/
theorem lieCurveEvalZero_coefficient (p : Polynomial A) :
    L.lieCurveEvalZero D i v w (algebraMap (Polynomial A) Sᶜ p) =
      (Polynomial.aeval (0:A)) p := by
  simp [lieCurveEvalZero]

private theorem originalCurvePolynomial_eps_fst :
    (fstHom A A A).comp (Polynomial.aeval (DualNumber.eps (R := A))) =
      Polynomial.aeval (0:A) := by
  apply Polynomial.algHom_ext
  simp

private theorem originalCurve_detEpsilon :
    IsUnit ((Polynomial.aeval (DualNumber.eps (R := A))) Cᶜ.det) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (((fstHom A A A).comp
    (Polynomial.aeval (DualNumber.eps (R := A)))) Cᶜ.det)
  rw [originalCurvePolynomial_eps_fst,L.originalCurve_detZero D i v w]
  exact isUnit_one

/-- Evaluation at epsilon is composed AFTER the genuine smooth-localization lift.
DualNumber A is not asserted smooth over A. Denominator units follow from fst. -/
def lieCurveEvalEpsilon : Sᶜ →ₐ[A] DualNumber A :=
  IsLocalization.Away.liftAlgHom (f := Polynomial.aeval (DualNumber.eps (R := A)))
    Cᶜ.det (L.originalCurve_detEpsilon D i v w)

/-- All polynomial coefficients retain the same epsilon evaluation. -/
theorem lieCurveEvalEpsilon_coefficient (p : Polynomial A) :
    L.lieCurveEvalEpsilon D i v w (algebraMap (Polynomial A) Sᶜ p) =
      (Polynomial.aeval (DualNumber.eps (R := A))) p := by
  simp [lieCurveEvalEpsilon]

/-- The whole localized evaluation triangle, not only the parameter coordinate. -/
theorem lieCurveEvalEpsilon_fst :
    (fstHom A A A).comp (L.lieCurveEvalEpsilon D i v w) =
      L.lieCurveEvalZero D i v w := by
  apply IsLocalization.algHom_ext (Submonoid.powers Cᶜ.det)
  apply AlgHom.ext
  intro p
  change (L.lieCurveEvalEpsilon D i v w (algebraMap (Polynomial A) Sᶜ p)).fst =
    L.lieCurveEvalZero D i v w (algebraMap (Polynomial A) Sᶜ p)
  rw [L.lieCurveEvalEpsilon_coefficient,L.lieCurveEvalZero_coefficient]
  exact AlgHom.congr_fun (originalCurvePolynomial_eps_fst (A := A)) p

end LocalDensityMass.BasedLattice
