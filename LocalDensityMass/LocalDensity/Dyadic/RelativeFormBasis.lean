import LocalDensityMass.LocalDensity.Dyadic.DyadicSmoothModelCoframe
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramDensityStabilization

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open VolumeMatrices MeasureTheory
open scoped TensorProduct ENNReal NNReal
universe u

/-- Upper-entry coordinates of the full symmetric matrix lattice. -/
def choFinal_upperEntries (R : Type u) [CommRing R] (n : ℕ) :
    symmetricLattice R n ≃ₗ[R] (BasedLattice.GramUpperIndex n → R) where
  toFun X ij := X.val ij.val.1 ij.val.2
  invFun x := ⟨fun i j => x ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩,
    Matrix.IsSymm.ext fun i j => by
      congr 1
      apply Subtype.ext
      exact Prod.ext (min_comm j i) (max_comm j i)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change X.val (min i j) (max i j) = X.val i j
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji]
      exact X.property.apply i j
  right_inv x := by
    funext ij
    change x ⟨(min ij.val.1 ij.val.2, max ij.val.1 ij.val.2), _⟩ = x ij
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_left ij.property) (max_eq_right ij.property))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Scalars

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F] [CharZero F]

theorem choFinal_weight_mul (a b : F) :
    determinantHaarWeight (a * b) = determinantHaarWeight a * determinantHaarWeight b := by
  classical
  by_cases ha : a = 0
  · simp [ha, determinantHaarWeight]
  by_cases hb : b = 0
  · simp [hb, determinantHaarWeight]
  have h : Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb :=
    Units.ext rfl
  rw [determinantHaarWeight, dite_eq_right (mul_ne_zero ha hb), h, map_mul, ENNReal.coe_mul]
  simp only [determinantHaarWeight, dite_eq_right ha, dite_eq_right hb]

open Classical in
theorem choFinal_weight_inv (a : F) :
    determinantHaarWeight a⁻¹ = if a = 0 then 0 else (determinantHaarWeight a)⁻¹ := by
  classical
  by_cases ha : a = 0
  · simp [ha, determinantHaarWeight]
  have h : Units.mk0 a⁻¹ (inv_ne_zero ha) = (Units.mk0 a ha)⁻¹ := Units.ext rfl
  rw [if_neg ha, determinantHaarWeight, dite_eq_right (inv_ne_zero ha), h, map_inv]
  rw [determinantHaarWeight, dite_eq_right ha, ENNReal.coe_inv]
  exact (distribHaarChar_pos (A := F) (g := Units.mk0 a ha)).ne'

theorem choFinal_weight_ne_zero {a : F} (ha : a ≠ 0) :
    determinantHaarWeight a ≠ 0 := by
  classical
  rw [determinantHaarWeight, dite_eq_right ha]
  exact ENNReal.coe_ne_zero.mpr (distribHaarChar_pos (A := F) (g := Units.mk0 a ha)).ne'

/-- The Haar weight of a quotient depends only on the two individual weights. -/
theorem choFinal_weight_div_congr {a b c d : F}
    (ha : determinantHaarWeight a = determinantHaarWeight c)
    (hb : determinantHaarWeight b = determinantHaarWeight d) :
    determinantHaarWeight (a / b) = determinantHaarWeight (c / d) := by
  classical
  have hz : b = 0 ↔ d = 0 := by
    constructor <;> intro he
    · by_contra hn
      rw [he] at hb
      exact choFinal_weight_ne_zero hn (by simpa [determinantHaarWeight] using hb.symm)
    · by_contra hn
      rw [he] at hb
      exact choFinal_weight_ne_zero hn (by simpa [determinantHaarWeight] using hb)
  rw [div_eq_mul_inv, div_eq_mul_inv, choFinal_weight_mul, choFinal_weight_mul,
    choFinal_weight_inv, choFinal_weight_inv, ha, hb]
  by_cases h : d = 0
  · simp only [h, hz.mpr h, if_pos rfl]
  · simp only [if_neg h, if_neg (fun he => h (hz.mp he))]

end Scalars

section IntegralBases

open FiniteExtension
local instance finalBasisPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalBasisCharZero : CharZero K := charZero K
local instance finalBasisNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalBasisUltra : IsUltrametricDist K := ultrametric K
local instance finalBasisProper : ProperSpace K := proper K
local instance finalBasisDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalBasisFintype : Fintype (Residue K) := residueFintype K
local instance finalBasisCharTwo : CharP (Residue K) 2 := residue_charTwo K
local notation "A" => Integers K

theorem choFinal_weight_integralUnit (a : Aˣ) :
    determinantHaarWeight (algebraMap A K (a : A)) = 1 := by
  simpa using integralCoframeWeight (base K) 0 a

set_option maxHeartbeats 800000 in
/-- Changing the integral basis of a fixed lattice changes the field
determinant by a scalar of Haar modulus one. -/
theorem choFinal_weight_baseChange_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module K Q]
    (b c : Module.Basis ι A P) (e : K ⊗[A] P ≃ₗ[K] Q) (v : ι → Q) :
    determinantHaarWeight (((b.baseChange K).map e).det v) =
      determinantHaarWeight (((c.baseChange K).map e).det v) := by
  let b' := (b.baseChange K).map e
  let c' := (c.baseChange K).map e
  have h := congrArg (fun f : Q [⋀^ι]→ₗ[K] K => f v) (b'.det.eq_smul_basis_det c')
  change b'.det v = b'.det c' * c'.det v at h
  have hu : b'.det c' = algebraMap A K (b.det c) := by
    change b'.det (fun j => e ((c.baseChange K) j)) = _
    simp_rw [Module.Basis.baseChange_apply]
    exact det_baseChange_map_one_tmul b e c
  change determinantHaarWeight (b'.det v) = _
  rw [h, choFinal_weight_mul, hu, ← (b.isUnit_det c).unit_spec,
    choFinal_weight_integralUnit K, one_mul]

variable {n : ℕ}
local notation "Upper" => BasedLattice.GramUpperIndex n

/-- Standard matrix bases commute with the literal extension of scalars. -/
theorem choFinal_matrixBasis_baseChange :
    (((Matrix.stdBasis A (Fin n) (Fin n)).baseChange K).map
      (gramMatrixScalarEquiv («A» := A) (F := K))) = Matrix.stdBasis K (Fin n) (Fin n) := by
  apply DFunLike.ext
  rintro ⟨i, j⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, gramMatrixScalarEquiv_one_tmul,
    Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [Matrix.single, ha, hb]

/-- Independent upper entries form the same integral and field bases. -/
theorem choFinal_formsBasis_baseChange :
    ((((Pi.basisFun A Upper).map (choFinal_upperEntries A n).symm).baseChange K).map
      (gramSymmetricScalarEquiv («A» := A) (F := K))) =
      (Pi.basisFun K Upper).map (choFinal_upperEntries K n).symm := by
  apply DFunLike.ext
  intro j
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    Module.Basis.map_apply, Module.Basis.map_apply]
  apply Subtype.ext
  rw [gramSymmetricScalarEquiv_one_tmul]
  ext a b
  change algebraMap A K ((Pi.basisFun A Upper j)
    ⟨(min a b, max a b), _⟩) = Pi.basisFun K Upper j ⟨(min a b, max a b), _⟩
  simp only [Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

end IntegralBases

end LocalDensityMass.Manuscript.Section08
