import LocalDensityMass.Foundations.CotangentTheory.GenericLocalDerivation
import LocalDensityMass.Geometry.WallForm.WallMinimumBlock
import LocalDensityMass.Lattice.GenericPairingRange

/-! Source eq3f logarithmic differentiation in same generic local ring.
The integral Y clears pi^s before tensor/exterior comparison. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
section MatrixCalculus
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

private theorem derivMatrix_mul (d : Derivation A R R) {n j k : ℕ}
    (X : Matrix (Fin n) (Fin j) R) (Y : Matrix (Fin j) (Fin k) R) :
    (X * Y).map d = X.map d * Y + X * Y.map d := by
  ext i b
  change d (∑ a, X i a * Y a b) =
    (∑ a, d (X i a) * Y a b) + ∑ a, X i a * d (Y a b)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [d.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem derivMatrix_constants (d : Derivation A R R) {n j : ℕ}
    (H : Matrix (Fin n) (Fin j) A) : (H.map (algebraMap A R)).map d = 0 := by
  ext i b
  exact d.map_algebraMap (H i b)

private theorem derivMatrix_smul (d : Derivation A R R) (a : R) (ha : d a = 0)
    {n j : ℕ} (X : Matrix (Fin n) (Fin j) R) :
    (a • X).map d = a • X.map d := by
  ext i b
  change d (a * X i b) = a * d (X i b)
  rw [d.leibniz]
  simp only [smul_eq_mul, ha, mul_zero, add_zero]

private theorem derivMatrix_transpose (d : Derivation A R R) {n j : ℕ}
    (X : Matrix (Fin n) (Fin j) R) : X.transpose.map d = (X.map d).transpose := rfl
private theorem derivMatrix_one (d : Derivation A R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map d = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.map_apply, Matrix.one_apply_eq, d.map_one_eq_zero, Matrix.zero_apply]
  · simp only [Matrix.map_apply, Matrix.one_apply_ne h, map_zero, Matrix.zero_apply]

private theorem derivMatrix_rows (d : Derivation A R R) (a : R) (ha : d a = 0)
    {n j : ℕ} (H : Matrix (Fin n) (Fin n) R)
    (hH : H.map d = 0) (Z : Matrix (Fin n) (Fin j) R)
    (Y : Matrix (Fin j) (Fin n) R) (hY : Z.transpose * H = a • Y) :
    (Z.map d).transpose * H = a • Y.map d := by
  have h := congrArg (fun M : Matrix (Fin j) (Fin n) R => M.map d) hY
  simpa only [derivMatrix_mul, derivMatrix_transpose, hH, Matrix.mul_zero,
    add_zero, derivMatrix_smul d a ha] using h

private theorem derivMatrix_scaledLog (d : Derivation A R R) (a : R) (ha : d a = 0)
    {n j : ℕ} (H : Matrix (Fin n) (Fin n) R)
    (hH : H.map d = 0) (Z : Matrix (Fin n) (Fin j) R)
    (K : Matrix (Fin j) (Fin j) R) (Y : Matrix (Fin j) (Fin n) R)
    (hY : Z.transpose * H = a • Y) (U V : Matrix (Fin n) (Fin n) R)
    (hU : U = 1 - Z * K * Y) :
    a • (V * U.map d) =
      -(V * Z.map d * K * Z.transpose + V * Z * K.map d * Z.transpose +
        V * Z * K * (Z.map d).transpose) * H := by
  have hdY := derivMatrix_rows d a ha H hH Z Y hY
  have hdU : U.map d =
      -(Z.map d * K * Y + Z * K.map d * Y + Z * K * Y.map d) := by
    rw [hU, Matrix.map_sub d (map_sub d), derivMatrix_one, zero_sub,
      derivMatrix_mul, derivMatrix_mul, Matrix.add_mul]
  calc
    a • (V * U.map d) =
        -(V * Z.map d * K * (a • Y) + V * Z * K.map d * (a • Y) +
          V * Z * K * (a • Y.map d)) := by
      rw [hdU]
      simp only [Matrix.mul_neg, Matrix.mul_add, smul_neg, smul_add,
        ← Matrix.mul_smul, Matrix.mul_assoc]
    _ = -(V * Z.map d * K * (Z.transpose * H) +
          V * Z * K.map d * (Z.transpose * H) +
          V * Z * K * ((Z.map d).transpose * H)) := by rw [← hY, ← hdY]
    _ = _ := by simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
end MatrixCalculus

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- Differentiate integral Y relation inside same R. No pi inverse is used. -/
theorem specialWallMinimum_derivative_rows
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    let d := L.specialTangentDerivation D m q ell
    ((LR.integralWallBlockZ gR B.W).map d).transpose * LR.gram =
      (algebraMap A Rₚ D.uniformizer)^B.scale • B.Y.map d := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ := L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  let d := L.specialTangentDerivation D m q ell
  exact derivMatrix_rows d _ (by simp only [d.leibniz_pow, d.map_algebraMap, smul_zero])
    LR.gram (derivMatrix_constants d L.gram) (LR.integralWallBlockZ gR B.W) B.Y B.rows

/-- Same eq3f scaled logarithmic derivative. The displayed coefficient matrix is
integral in R;its tensor-square/exterior membership is separate. -/
theorem specialWallMinimum_scaledLog
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    let u := B.point LR (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm).ne_zero
    let d := L.specialTangentDerivation D m q ell
    let Z := LR.integralWallBlockZ gR B.W
    let K := B.E⁻¹
    (algebraMap A Rₚ D.uniformizer)^B.scale • (u.inverse * u.matrix.map d) =
      -(u.inverse * Z.map d * K * Z.transpose +
        u.inverse * Z * K.map d * Z.transpose +
        u.inverse * Z * K * (Z.map d).transpose) * LR.gram := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ := L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  let u := B.point LR (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm).ne_zero
  let d := L.specialTangentDerivation D m q ell
  exact derivMatrix_scaledLog d _
    (by simp only [d.leibniz_pow, d.map_algebraMap, smul_zero]) LR.gram
    (derivMatrix_constants d L.gram) (LR.integralWallBlockZ gR B.W) B.E⁻¹ B.Y B.rows
    u.matrix u.inverse rfl

end LocalDensityMass.BasedLattice
