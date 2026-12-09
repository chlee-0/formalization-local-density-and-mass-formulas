import LocalDensityMass.Geometry.Smoothening.IntegralLieCurveCoefficients
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic
import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlock
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic

/-! Forward-Lie smooth Wall curve: point construction,
smooth test algebra, both arrays and the lift. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (v w : L.normLattice D.uniformizer i)

/-- C(t)=J+tK, with the manuscript's LOWER mixed coefficient. -/
def lieCurveBlock {T : Type u} [CommRing T] [Algebra A T] (t : T) :
    Matrix (Fin 2) (Fin 2) T :=
  (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) T) +
    t • (L.lieCurveSlope D i v w).map (algebraMap A T)

private theorem originalCurveConstant_skew (T : Type u) [CommRing T] :
    (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) T).transpose =
      -(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) T) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private theorem originalCurve_YZ {T : Type u} [CommRing T] [Algebra A T] (t : T) :
    ((L.lieCurveRows D i v w).map (algebraMap A T)) *
      (t • (L.lieCurveColumns D i v w).map (algebraMap A T)) =
      L.lieCurveBlock D i v w t + (L.lieCurveBlock D i v w t).transpose := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M.map (algebraMap A T))
    (L.lieCurveRows_columns D i v w)
  have hQP : (L.lieCurveRows D i v w).map (algebraMap A T) *
      (L.lieCurveColumns D i v w).map (algebraMap A T) =
      (L.lieCurveSlope D i v w).map (algebraMap A T) +
        ((L.lieCurveSlope D i v w).map (algebraMap A T)).transpose := by
    simpa only [Matrix.map_mul, Matrix.map_add (algebraMap A T) (map_add _),
      Matrix.transpose_map] using h
  rw [Matrix.mul_smul,hQP,smul_add]
  unfold lieCurveBlock
  rw [Matrix.transpose_add,Matrix.transpose_smul,originalCurveConstant_skew T]
  abel

private theorem originalCurve_ZY {T : Type u} [CommRing T] [Algebra A T] (t : T) :
    (t • (L.lieCurveColumns D i v w).map (algebraMap A T)).transpose *
      L.gram.map (algebraMap A T) =
      (t*(algebraMap A T D.uniformizer)^i) •
        (L.lieCurveRows D i v w).map (algebraMap A T) := by
  have hPQ : ((L.lieCurveColumns D i v w).map (algebraMap A T)).transpose *
      L.gram.map (algebraMap A T) =
      (algebraMap A T D.uniformizer)^i •
        (L.lieCurveRows D i v w).map (algebraMap A T) := by
    rw [← Matrix.transpose_map,← Matrix.map_mul,L.lieCurveRows_gram D i v w]
    ext a j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_pow]
  rw [Matrix.transpose_smul,Matrix.smul_mul,hPQ,smul_smul]

/-- Exact source polynomial C(X), before localizing. -/
def lieCurvePolynomial : Matrix (Fin 2) (Fin 2) (Polynomial A) :=
  L.lieCurveBlock D i v w Polynomial.X

/-- Same source A[t,det C(t)^-1], with its one-variable polynomial ring. -/
abbrev lieCurveRing : Type u :=
  Localization.Away (L.lieCurvePolynomial D i v w).det

local notation "Sᶜ" => L.lieCurveRing D i v w
local notation "tᶜ" => algebraMap (Polynomial A) Sᶜ Polynomial.X
local notation "Eᶜ" => Matrix.map (L.lieCurvePolynomial D i v w) (algebraMap (Polynomial A) Sᶜ)

private theorem originalCurvePolynomial_map {T : Type u} [CommRing T] [Algebra A T]
    (f : Polynomial A →ₐ[A] T) :
    (L.lieCurvePolynomial D i v w).map f =
      L.lieCurveBlock D i v w (f Polynomial.X) := by
  unfold lieCurvePolynomial lieCurveBlock
  rw [Matrix.map_add f (map_add f)]
  apply congrArg₂ (fun X Y : Matrix (Fin 2) (Fin 2) T => X + Y)
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a b
    change f (Polynomial.X * algebraMap A (Polynomial A)
      (L.lieCurveSlope D i v w a b)) =
        f Polynomial.X * algebraMap A T (L.lieCurveSlope D i v w a b)
    rw [map_mul,f.commutes]

/-- The same source principal localization is genuinely smooth over A. -/
theorem lieCurveRing_smooth : Algebra.Smooth A Sᶜ := by
  letI : Algebra.Smooth A (Polynomial A) := ⟨inferInstance,inferInstance⟩
  letI := Algebra.Smooth.of_isLocalization_Away (A := Sᶜ)
    (L.lieCurvePolynomial D i v w).det
  exact Algebra.Smooth.comp A (Polynomial A) Sᶜ

theorem lieCurvePolynomial_det_isUnit : IsUnit Eᶜ.det := by
  have hd : algebraMap (Polynomial A) Sᶜ (L.lieCurvePolynomial D i v w).det =
      Eᶜ.det := by
    simpa only [RingHom.mapMatrix_apply] using
      (algebraMap (Polynomial A) Sᶜ).map_det (L.lieCurvePolynomial D i v w)
  rw [← hd]
  exact IsLocalization.Away.algebraMap_isUnit (L.lieCurvePolynomial D i v w).det

/-- The source smooth Wall curve is a-Gram point.
Both inverse laws and the entire Gram equation come from WallBlock.point. -/
def lieCurvePoint : NaiveOrthogonal.Point L.gram Sᶜ := by
  let Z := tᶜ • (L.lieCurveColumns D i v w).map (algebraMap A Sᶜ)
  let Y := (L.lieCurveRows D i v w).map (algebraMap A Sᶜ)
  have hE : Eᶜ = L.lieCurveBlock D i v w tᶜ :=
    L.originalCurvePolynomial_map D i v w (IsScalarTower.toAlgHom A (Polynomial A) Sᶜ)
  have hYZ : Y*Z=Eᶜ+Eᶜ.transpose := by
    rw [hE]
    exact L.originalCurve_YZ D i v w tᶜ
  have hZY : Z.transpose*L.gram.map (algebraMap A Sᶜ) =
      (tᶜ*(algebraMap A Sᶜ D.uniformizer)^i) • Y :=
    L.originalCurve_ZY D i v w tᶜ
  let p := WallBlock.point (L.gram.map (algebraMap A Sᶜ))
    (tᶜ*(algebraMap A Sᶜ D.uniformizer)^i) Z Eᶜ Y
    (L.gram_symmetric.map (algebraMap A Sᶜ)) (L.lieCurvePolynomial_det_isUnit D i v w) hYZ hZY
  exact { matrix := p.matrix
          inverse := p.inverse
          mul_inverse := p.mul_inverse
          inverse_mul := p.inverse_mul
          gram_eq := by
            simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using p.gram_eq }

/-- Every forward curve entry retains the order I-t P C(t)^-1 Q. -/
theorem lieCurvePoint_matrix :
    (L.lieCurvePoint D i v w).matrix =
      1-(tᶜ • (L.lieCurveColumns D i v w).map (algebraMap A Sᶜ))*Eᶜ⁻¹*
        (L.lieCurveRows D i v w).map (algebraMap A Sᶜ) := rfl

/-- Every inverse curve entry retains the transpose-inverse formula. -/
theorem lieCurvePoint_inverse :
    (L.lieCurvePoint D i v w).inverse =
      1-(tᶜ • (L.lieCurveColumns D i v w).map (algebraMap A Sᶜ))*(Eᶜ⁻¹).transpose*
        (L.lieCurveRows D i v w).map (algebraMap A Sᶜ) := rfl

section ActualSourceLift
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (m : ℕ)

/-- The smooth principal-localization curve gives its CG map.
No curve lift, isometry, smoothness or model certificate is supplied. -/
def lieCurveAlgebraMap :
    (L.geometricDilatationStage D m).carrier →ₐ[A] Sᶜ := by
  letI : Algebra.Smooth A Sᶜ := L.lieCurveRing_smooth D i v w
  exact L.isometryAlgebraMap D m Sᶜ (L.lieCurvePoint D i v w)

/-- Entire comparison, retaining both curve arrays and all scalars. -/
theorem lieCurveAlgebraMap_comparison :
    (L.lieCurveAlgebraMap D i v w m).comp
        (L.geometricDilatationSourceCoordinateMap D m) =
      NaiveOrthogonal.lift L.gram (L.lieCurvePoint D i v w) := by
  letI : Algebra.Smooth A Sᶜ := L.lieCurveRing_smooth D i v w
  exact L.isometryAlgebraMap_comparison D m Sᶜ (L.lieCurvePoint D i v w)
end ActualSourceLift

end LocalDensityMass.BasedLattice
