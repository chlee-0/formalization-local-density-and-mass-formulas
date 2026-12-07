import LocalDensityMass.LocalDensity.Odd.WeightedGramAction

/-! The adjoint and adjoint norm on the independent weighted coordinates. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R T : Type*} [CommRing R] [Algebra A R] [CommRing T] [Algebra A T]

private def gramCoefficient {i : J.ScaleIndex} (a : J.ScaleFiber i) : R :=
  algebraMap A R (J.unit a.val : A)

private def inverseGramCoefficient {i : J.ScaleIndex} (a : J.ScaleFiber i) : R :=
  algebraMap A R (↑(J.unit a.val)⁻¹ : A)

private theorem inverse_mul_coefficient {i : J.ScaleIndex} (a : J.ScaleFiber i) :
    J.inverseGramCoefficient (R := R) a * J.gramCoefficient a = 1 := by
  rw [inverseGramCoefficient, gramCoefficient, ← map_mul, Units.inv_mul, map_one]

private theorem coefficient_mul_inverse {i : J.ScaleIndex} (a : J.ScaleFiber i) :
    J.gramCoefficient (R := R) a * J.inverseGramCoefficient a = 1 := by
  rw [mul_comm, J.inverse_mul_coefficient]

private theorem normalizedGramOver_eq_diagonal_adjoint (i : J.ScaleIndex) :
    J.normalizedGramOver R i = Matrix.diagonal (fun a => J.gramCoefficient a) := by
  ext a b
  by_cases h : a = b <;> simp [normalizedGramOver, normalizedGram, gramCoefficient, h]

private theorem excess_eq_intervalDistance (i k j : ℕ) :
    ((k - i) + (j - k)) - (j - i) = (min i j - k) + (k - max i j) := by
  omega

/-- On the independently divided coordinates the adjoint is
(D_i^{-1} X_{ji}^{\mathsf T} D_j), using the normalized Gram blocks. -/
def weightedAdjoint (X : J.BlockCoordinates R) : J.BlockCoordinates R :=
  fun i j a b => J.inverseGramCoefficient a * X j i b a * J.gramCoefficient b

/-- The weighted adjoint is an involution over every test algebra. -/
theorem weightedAdjoint_involutive :
    Function.Involutive (J.weightedAdjoint (R := R)) := by
  intro X
  funext i j a b
  simp only [weightedAdjoint]
  calc
    _ = (J.inverseGramCoefficient (R := R) a * J.gramCoefficient a) *
        (J.inverseGramCoefficient (R := R) b * J.gramCoefficient b) * X i j a b := by ring
    _ = _ := by rw [J.inverse_mul_coefficient, J.inverse_mul_coefficient, one_mul, one_mul]

/-- Transposition of the independent weighted product reverses its factors. -/
theorem weightedAdjoint_weightedMul (X Y : J.BlockCoordinates R) :
    J.weightedAdjoint (J.weightedMul X Y) =
      J.weightedMul (J.weightedAdjoint Y) (J.weightedAdjoint X) := by
  funext i j a b
  simp only [weightedAdjoint, J.weightedMul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  rw [excess_eq_intervalDistance, excess_eq_intervalDistance, min_comm j.val i.val,
    max_comm j.val i.val]
  let t : R := algebraMap A R π ^ ((min i.val j.val - k.val) + (k.val - max i.val j.val))
  let z := J.inverseGramCoefficient a * (t * (X j k b c * Y k i c a)) * J.gramCoefficient b
  change z = t * ((J.inverseGramCoefficient a * Y k i c a * J.gramCoefficient c) *
    (J.inverseGramCoefficient c * X j k b c * J.gramCoefficient b))
  calc
    z = z * (J.gramCoefficient (R := R) c * J.inverseGramCoefficient c) := by
      rw [J.coefficient_mul_inverse, mul_one]
    _ = _ := by dsimp [z]; ring

/-- The identity is self-adjoint. -/
theorem weightedAdjoint_blockIdentity :
    J.weightedAdjoint (J.blockIdentity : J.BlockCoordinates R) = J.blockIdentity := by
  classical
  funext i j a b
  by_cases h : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      simp [weightedAdjoint, blockIdentity, J.inverse_mul_coefficient]
    · simp [weightedAdjoint, blockIdentity, hab, Ne.symm hab]
  · simp [weightedAdjoint, blockIdentity, h, Ne.symm h]

/-- Base change commutes with the weighted adjoint, including nonflat tests. -/
theorem map_weightedAdjoint (f : R →ₐ[A] T) (X : J.BlockCoordinates R) :
    J.mapBlocks f (J.weightedAdjoint X) = J.weightedAdjoint (J.mapBlocks f X) := by
  funext i j a b
  simp only [mapBlocks, Matrix.map_apply, weightedAdjoint, inverseGramCoefficient,
    gramCoefficient, map_mul, AlgHom.commutes]

/-- Multiplication by the adjoint on the left gives the exact divided Gram,
with each block row multiplied by its inverse normalized coefficient. -/
theorem weightedMul_weightedAdjoint_self (X : J.BlockCoordinates R)
    (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
    J.weightedMul (J.weightedAdjoint X) X i j a b =
      algebraMap A R (↑(J.unit a.val)⁻¹ : A) * J.dividedGram X i j a b := by
  change _ = J.inverseGramCoefficient a * _
  have hentry (k : J.ScaleIndex) :
      ((X k i)ᵀ * J.normalizedGramOver R k * X k j) a b =
        ∑ c : J.ScaleFiber k, X k i c a * (J.gramCoefficient c * X k j c b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [J.normalizedGramOver_eq_diagonal_adjoint, Matrix.diagonal_mul,
      Matrix.transpose_apply]
  simp only [J.weightedMul_apply, J.dividedGram_apply, excess_eq_intervalDistance,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry]
  simp only [Matrix.mul_apply, weightedAdjoint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The divided Gram equation is the identity adjoint norm. -/
theorem dividedGram_eq_iff_weightedAdjoint (X : J.BlockCoordinates R) :
    J.dividedGram X = J.originalDividedGram ↔
      J.weightedMul (J.weightedAdjoint X) X = J.blockIdentity := by
  have hunit (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
      (J.blockIdentity : J.BlockCoordinates R) i j a b =
        J.inverseGramCoefficient a * (J.originalDividedGram : J.BlockCoordinates R) i j a b := by
    let I : J.BlockCoordinates R := J.blockIdentity
    have hn := J.weightedMul_weightedAdjoint_self I i j a b
    change J.weightedMul (J.weightedAdjoint I) I i j a b =
      J.inverseGramCoefficient a * J.dividedGram I i j a b at hn
    simpa only [I, J.weightedAdjoint_blockIdentity, J.blockIdentity_weightedMul,
      originalDividedGram] using hn
  constructor
  · intro h
    funext i j a b
    rw [J.weightedMul_weightedAdjoint_self, h]
    exact (hunit i j a b).symm
  · intro h
    funext i j a b
    have hentry := congrFun (congrFun (congrFun (congrFun h i) j) a) b
    rw [J.weightedMul_weightedAdjoint_self, hunit i j a b] at hentry
    change J.inverseGramCoefficient a * J.dividedGram X i j a b =
      J.inverseGramCoefficient a * J.originalDividedGram i j a b at hentry
    have hc := congrArg (fun x : R => J.gramCoefficient a * x) hentry
    simpa only [← mul_assoc, J.coefficient_mul_inverse, one_mul] using hc

end LocalDensity.Odd.JordanBasis
