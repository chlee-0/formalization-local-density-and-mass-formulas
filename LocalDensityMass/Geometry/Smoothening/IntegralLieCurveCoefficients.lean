import LocalDensityMass.LocalDensity.Dyadic.PhysicalExterior
import LocalDensityMass.Foundations.OrthogonalGroups.IntegralQuadratic
import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlock

/-! Forward-Lie curve coefficients. These retain the exact
lower-left mixed term. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (v w : L.normLattice D.uniformizer i)

private def originalCurveVectors : Fin 2 → L.normLattice D.uniformizer i := ![v,w]

/-- Same P=(v,w), with column order. -/
def lieCurveColumns : Matrix (Fin n) (Fin 2) A :=
  fun j a => (L.originalCurveVectors D i v w a).val j

/-- Same integral Q=pi^-i P^t H. Its quotients are supplied by B_i membership, not by a caller divisibility or coefficient certificate. -/
def lieCurveRows : Matrix (Fin 2) (Fin n) A :=
  fun a j => Classical.choose
    ((L.originalCurveVectors D i v w a).property.1 (Pi.single j (1:A)))

private theorem originalCurveRows_single (a : Fin 2) (j : Fin n) :
    D.uniformizer^i * L.lieCurveRows D i v w a j =
      L.h (L.originalCurveVectors D i v w a).val (Pi.single j 1) :=
  (Classical.choose_spec
    ((L.originalCurveVectors D i v w a).property.1 (Pi.single j (1:A)))).symm

/-- Every row is the h/pi^i functional, including all coordinates. -/
theorem lieCurveRows_pairing (a : Fin 2) (y : Fin n → A) :
    D.uniformizer^i * (∑ j : Fin n, L.lieCurveRows D i v w a j * y j) =
      L.h (L.originalCurveVectors D i v w a).val y := by
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1:A) := by
    ext j
    simp [Pi.single_apply,mul_ite]
  calc
    _ = ∑ j : Fin n, y j * L.h (L.originalCurveVectors D i v w a).val
        (Pi.single j 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← L.originalCurveRows_single D i v w a j]
      ring
    _ = L.h (L.originalCurveVectors D i v w a).val
        (∑ j : Fin n, y j • Pi.single j (1:A)) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [← hy]

/-- Exact lower-triangular slope. No inverse2/pi is used in A. -/
def lieCurveSlope : Matrix (Fin 2) (Fin 2) A :=
  !![L.integralQValue D.uniformizer i v,0;
      QuadraticMap.polar (L.integralQValue D.uniformizer i) v w,
        L.integralQValue D.uniformizer i w]

private theorem originalCurveSlope_spec (a b : Fin 2) :
    D.uniformizer^i *
      (L.lieCurveSlope D i v w a b + L.lieCurveSlope D i v w b a) =
      L.h (L.originalCurveVectors D i v w a).val
        (L.originalCurveVectors D i v w b).val := by
  fin_cases a <;> fin_cases b
  · change D.uniformizer^i *
      (L.integralQValue D.uniformizer i v + L.integralQValue D.uniformizer i v) =
        L.h v.val v.val
    calc
      _ = (2*D.uniformizer^i)*L.integralQValue D.uniformizer i v := by ring
      _ = L.Q v.val := L.integralQValue_spec D.uniformizer i v
      _ = _ := rfl
  · change D.uniformizer^i *
      (0+QuadraticMap.polar (L.integralQValue D.uniformizer i) v w) = L.h v.val w.val
    simpa only [zero_add] using L.integralQValue_polar_spec D.uniformizer i v w
  · change D.uniformizer^i *
      (QuadraticMap.polar (L.integralQValue D.uniformizer i) v w+0) = L.h w.val v.val
    simpa only [add_zero] using
      (L.integralQValue_polar_spec D.uniformizer i v w).trans (L.h_symmetric.eq v.val w.val)
  · change D.uniformizer^i *
      (L.integralQValue D.uniformizer i w + L.integralQValue D.uniformizer i w) =
        L.h w.val w.val
    calc
      _ = (2*D.uniformizer^i)*L.integralQValue D.uniformizer i w := by ring
      _ = L.Q w.val := L.integralQValue_spec D.uniformizer i w
      _ = _ := rfl

/-- The full normalized block equation QP=K+Kt, over A. -/
theorem lieCurveRows_columns :
    L.lieCurveRows D i v w * L.lieCurveColumns D i v w =
      L.lieCurveSlope D i v w + (L.lieCurveSlope D i v w).transpose := by
  ext a b
  apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
  calc
    _ = L.h (L.originalCurveVectors D i v w a).val
        (L.originalCurveVectors D i v w b).val :=
      L.lieCurveRows_pairing D i v w a (L.originalCurveVectors D i v w b).val
    _ = _ := (L.originalCurveSlope_spec D i v w a b).symm

/-- Every entry of the PtH=pi^i Q, over A. -/
theorem lieCurveRows_gram :
    (L.lieCurveColumns D i v w).transpose * L.gram =
      D.uniformizer^i • L.lieCurveRows D i v w := by
  ext a j
  change (∑ x : Fin n, (L.originalCurveVectors D i v w a).val x * L.gram x j) =
    D.uniformizer^i * L.lieCurveRows D i v w a j
  rw [L.originalCurveRows_single D i v w a j]
  simp only [h,Matrix.toBilin'_apply',Matrix.mulVec_single_one,Matrix.col_apply,dotProduct]

/-- Integral tangent P J Q of the smooth Wall curve. -/
def lieCurveTangentMatrix : Matrix (Fin n) (Fin n) A :=
  L.lieCurveColumns D i v w * (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) A) * L.lieCurveRows D i v w

/-- Whole field coefficient comparison for the integral tangent. Only F inverts pi. -/
theorem lieCurveTangentMatrix_fraction :
    (L.lieCurveTangentMatrix D i v w).map (algebraMap A F) =
      ((algebraMap A F D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
            (fun j => algebraMap A F (w.val j)) -
          Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
            (fun j => algebraMap A F (v.val j))) * L.gram.map (algebraMap A F)) := by
  let f := algebraMap A F
  let P := (L.lieCurveColumns D i v w).map f
  let Q := (L.lieCurveRows D i v w).map f
  let J := (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) A).map f
  have hp : f D.uniformizer ≠ 0 := by
    intro hz
    exact D.uniformizer_irreducible.ne_zero
      ((IsFractionRing.injective A F) (hz.trans (map_zero _).symm))
  have hPQ : P.transpose * L.gram.map f = (f D.uniformizer)^i • Q := by
    rw [show P.transpose = (L.lieCurveColumns D i v w).transpose.map f from
      Matrix.transpose_map.symm,← Matrix.map_mul,L.lieCurveRows_gram D i v w]
    ext a j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_pow,Q]
  have hQ : Q = (f D.uniformizer)⁻¹^i • (P.transpose * L.gram.map f) := by
    rw [hPQ,smul_smul,← mul_pow,inv_mul_cancel₀ hp,one_pow,one_smul]
  have hPJP : P*J*P.transpose =
      Matrix.vecMulVec (fun j => f (v.val j)) (fun j => f (w.val j)) -
        Matrix.vecMulVec (fun j => f (w.val j)) (fun j => f (v.val j)) := by
    ext j k
    simp [P,J,lieCurveColumns,originalCurveVectors,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.vecMulVec_apply]
    <;> ring
  simp only [lieCurveTangentMatrix,Matrix.map_mul]
  change P*J*Q = _
  rw [hQ,Matrix.mul_smul,← Matrix.mul_assoc,hPJP]

/-- Same exterior rho generator, with the integral curve tangent as preimage. -/
theorem lieCurveTangentMatrix_eq_rho :
    (L.lieCurveTangentMatrix D i v w).map (algebraMap A F) =
      L.exteriorLieMap (((algebraMap A F D.uniformizer)⁻¹^i) •
        exteriorPower.ιMulti F 2 ![fun j => algebraMap A F (v.val j),
          fun j => algebraMap A F (w.val j)]) := by
  rw [L.exteriorLieMap_scaled_wedge D i v w]
  exact L.lieCurveTangentMatrix_fraction D i v w

end LocalDensityMass.BasedLattice
