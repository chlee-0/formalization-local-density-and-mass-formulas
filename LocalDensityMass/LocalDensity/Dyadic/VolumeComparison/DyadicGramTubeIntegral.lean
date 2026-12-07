import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeSquareStep
import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.Lattice.GramUpperImage

/-! Integral product coordinates on the fixed bilinear Gram. -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology Matrix.Norms.Elementwise NNReal

namespace LocalDensityMass.Manuscript.Section08

section FiniteExtension

open LocalDensityMass.FiniteExtension

local instance gramTubeIntegralPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance gramTubeIntegralCharZero : CharZero K := charZero K
local instance gramTubeIntegralUltrametric : IsUltrametricDist K := ultrametric K
local instance gramTubeIntegralComplete : CompleteSpace K := complete_field K
local instance gramTubeIntegralProper : ProperSpace K := proper K
local instance gramTubeIntegralIntegersDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramTubeIntegralResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramTubeIntegralResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ}

local notation "A" => Integers K
local notation "π" => DyadicBase.uniformizer (base K)
local notation "e" => DyadicBase.ramificationIndex (base K)
local notation "ιA" => Subring.subtype (Integers K)
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))
local notation "I" => IsLocalRing.maximalIdeal (Integers K)
local notation "MK" => Matrix (Fin n) (Fin n) K
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "hna" => (isNonarchimedean_spectralNorm (K := ℚ_[2]) (L := K))

open GramTubeSupport

private theorem uniformizer_ne_zero : ιA π ≠ 0 :=
  fun h => (base K).uniformizer_irreducible.ne_zero (Subtype.val_injective (h.trans (map_zero ιA).symm))

theorem GramTubeSupport.uniformizer_norm_lt_one : ‖ιA π‖ < 1 := by
  have h := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
    (base K).uniformizer_irreducible.not_isUnit
  change ‖ιA π‖₊ < 1 at h
  exact_mod_cast h

private theorem unit_norm (u : Aˣ) : ‖ιA (u : A)‖ = 1 := by
  have h1 := (NormedDyadicField.integer_mem_iff K _).mp (u : A).property
  have h2 := (NormedDyadicField.integer_mem_iff K _).mp (↑(u⁻¹) : A).property
  have hmul : ‖ιA (u : A)‖ * ‖ιA (↑(u⁻¹) : A)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  exact le_antisymm h1 (hmul ▸ mul_le_of_le_one_right (norm_nonneg _) h2)

private theorem norm_two_uniformizer : ‖(2 : K)‖ = ‖ιA π‖ ^ e := by
  have h := congrArg ιA (base K).two_eq
  simp only [map_ofNat, map_mul, map_pow] at h
  rw [h, norm_mul, unit_norm, one_mul, norm_pow]

variable (L : LocalDensityMass.BasedLattice (Integers K) K n)

local notation "δ" => (LocalDensityMass.BasedLattice.gram L : MA)

private theorem gram_det_ne_zero : (δ).det ≠ 0 := by
  intro h
  apply LocalDensityMass.BasedLattice.generic_det_ne_zero L
  change ((algebraMap A K).mapMatrix δ).det = 0
  rw [← RingHom.map_det, h, map_zero]

private theorem fieldGram_det_unit : IsUnit (J δ).det :=
  isUnit_iff_ne_zero.mpr (LocalDensityMass.BasedLattice.generic_det_ne_zero L)

/-- The determinant supplies a bound on denominators of the inverse Gram. -/
theorem gramTube_inverseBound :
    ∃ b : ℕ, IsDiscreteValuationRing.addVal A (δ).det = (b : ℕ∞) ∧
      ∀ i k : Fin n, (ιA π) ^ b * (J δ)⁻¹ i k ∈ (Integers K : Set K) := by
  obtain ⟨b, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (gram_det_ne_zero K L) (base K).uniformizer_irreducible
  refine ⟨b, ?_, ?_⟩
  · rw [hu, IsDiscreteValuationRing.addVal_def' u (base K).uniformizer_irreducible]
  · let S := J δ
    let P := ιA π
    let v := ιA (u : A)
    have hdet : S.det = v * P ^ b := by
      change ((ιA).mapMatrix δ).det = _
      rw [← RingHom.map_det, hu, map_mul, map_pow]
    have hv : v ≠ 0 := (u.isUnit.map ιA).ne_zero
    have hP : P ≠ 0 := uniformizer_ne_zero K
    have hscale : P ^ b * S.det⁻¹ = v⁻¹ := by
      rw [hdet]
      field_simp [hv, hP] <;> ring
    have hvInv : v⁻¹ = ιA (↑(u⁻¹) : A) := by
      apply inv_eq_of_mul_eq_one_right
      change ιA (u : A) * ιA (↑(u⁻¹) : A) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    intro i k
    change P ^ b * S⁻¹ i k ∈ (Integers K : Set K)
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← mul_assoc, hscale, hvInv]
    have hadj : S.adjugate = J (δ).adjugate := ((ιA).map_adjugate δ).symm
    rw [hadj]
    exact (Integers K).mul_mem (↑(u⁻¹) : A).property ((δ).adjugate i k).property

/-- All integral matrices satisfying the literal Gram tube condition. -/
abbrev DyadicGramTube (r : ℕ) :=
  {X : MA // ∀ i k : Fin n, (X.transpose * δ * X - δ) i k ∈ I ^ r}

/-- The integral isometries on the chosen basis of the lattice. -/
abbrev DyadicGramIsometries :=
  {g : MA // g.transpose * δ * g = δ}

/-- The transverse ball, in the upper-entry coordinates. -/
abbrev DyadicGramErrors (r : ℕ) :=
  {y : Upper → A // ∀ q, y q ∈ I ^ r}

/-- The integral matrix equation realizes integral isometries. -/
theorem dyadicGramIsometry_isUnit (g : DyadicGramIsometries K L) : IsUnit g.val := by
  have hgDet := congrArg Matrix.det g.property
  simp only [Matrix.det_mul, Matrix.det_transpose] at hgDet
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply IsUnit.of_mul_eq_one g.val.det
  apply mul_right_cancel₀ (gram_det_ne_zero K L)
  calc
    g.val.det * g.val.det * (δ).det = g.val.det * (δ).det * g.val.det :=
      mul_right_comm _ _ _
    _ = 1 * (δ).det := by rw [hgDet, one_mul]

def GramTubeSupport.gramError {R : Type*} [CommRing R]
    (S X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  X.transpose * S * X - S

private theorem gramError_symm {R : Type*} [CommRing R]
    (S X : Matrix (Fin n) (Fin n) R) (hS : S.transpose = S) :
    (gramError S X).transpose = gramError S X := by
  simp only [gramError, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS, mul_assoc]

def GramTubeSupport.upperError (X : MA) : Upper → A :=
  fun q => gramError δ X q.1.1 q.1.2

theorem GramTubeSupport.completion_upperError (X : MA) :
    BasedLattice.gramSymmOfUpper (upperError K L X) = gramError δ X := by
  have hs := gramError_symm δ X L.gram_symmetric
  apply Matrix.ext
  intro i k
  by_cases h : i ≤ k
  · rw [BasedLattice.gramSymmOfUpper, Matrix.of_apply, dif_pos h] <;> rfl
  · rw [BasedLattice.gramSymmOfUpper, Matrix.of_apply, dif_neg h]
    change gramError δ X k i = gramError δ X i k
    exact congrArg (fun M : MA => M i k) hs

private theorem completion_mem {r : ℕ} (y : DyadicGramErrors K (n := n) r) (i k : Fin n) :
    BasedLattice.gramSymmOfUpper y.val i k ∈ I ^ r := by
  unfold BasedLattice.gramSymmOfUpper
  rw [Matrix.of_apply]
  split <;> exact y.property _

private theorem mapMatrix_inj : Function.Injective (J : MA →+* MK) := by
  intro X Y h
  apply Matrix.ext
  intro i k
  exact Subtype.val_injective (congrArg (fun T : MK => T i k) h)

theorem GramTubeSupport.normalizedError_mem (Y : MA) {b r : ℕ} (hDepth : b + 2 * e + 1 ≤ r)
    (hInv : ∀ i k : Fin n, (ιA π) ^ b * (J δ)⁻¹ i k ∈ (Integers K : Set K))
    (hError : ∀ i k, Y i k ∈ I ^ r) :
    gramTubeNormalizedError (ιA π) (J δ) (J Y) ∈ closedBall 0 1 := by
  let p := ιA π
  let S := J δ
  have hp := uniformizer_norm_lt_one K
  have hInvEntry (i k : Fin n) : ‖p‖ ^ b * ‖S⁻¹ i k‖ ≤ 1 := by
    simpa only [norm_mul, norm_pow] using (NormedDyadicField.integer_mem_iff K _).mp (hInv i k)
  have hErrorEntry (i k : Fin n) : ‖J Y i k‖ ≤ ‖p‖ ^ (b + (2 * e + 1)) := by
    have h := hError i k
    change Y i k ∈ (↑(I ^ r) : Set A) at h
    rw [NormedDyadicField.maximalIdeal_pow_eq_closedBall K π (base K).uniformizer_irreducible,
      mem_closedBall, dist_zero_right] at h
    exact h.trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le (by omega))
  have hProduct : ‖S⁻¹ * J Y‖ ≤ ‖p‖ ^ (2 * e + 1) := by
    refine (Matrix.norm_le_iff (pow_nonneg (norm_nonneg _) _)).2 fun i k => ?_
    rw [Matrix.mul_apply]
    apply Finset.sum_induction _ (fun z : K => ‖z‖ ≤ ‖p‖ ^ (2 * e + 1))
    · intro a c ha hc
      exact (hna a c).trans (max_le ha hc)
    · simp
    · intro m _
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (hErrorEntry m k) (norm_nonneg _)).trans
      rw [pow_add ‖p‖ b, ← mul_assoc, mul_comm ‖S⁻¹ i m‖]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hInvEntry i m)
  have h4p : ‖(4 : K) * p‖ = ‖p‖ ^ (2 * e + 1) := by
    rw [show (4 : K) = 2 ^ 2 by norm_num, norm_mul, norm_pow, norm_two_uniformizer,
      ← pow_mul, pow_succ, Nat.mul_comm e 2]
  rw [mem_closedBall, dist_zero_right]
  change ‖((4 : K) * p)⁻¹ • (S⁻¹ * J Y)‖ ≤ 1
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  apply (div_le_iff₀ (norm_pos_iff.mpr
    (mul_ne_zero (by norm_num) (uniformizer_ne_zero K)))).2
  change ‖S⁻¹ * J Y‖ ≤ 1 * ‖(4 : K) * p‖
  rw [one_mul, h4p]
  exact hProduct

def GramTubeSupport.integralRoot (Y : MA) : MA :=
  let U := squareStepRoot hna (ιA π) (uniformizer_norm_lt_one K)
    (gramTubeNormalizedError (ιA π) (J δ) (J Y))
  have hU : U ∈ closedBall 0 1 :=
    squareStepRoot_mem hna (ιA π) (uniformizer_norm_lt_one K)
      (gramTubeNormalizedError (ιA π) (J δ) (J Y))
  have hNorm : ‖U‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hU
  fun i k => ⟨U i k, (NormedDyadicField.integer_mem_iff K _).mpr
    ((Matrix.norm_entry_le_entrywise_sup_norm U).trans hNorm)⟩

def GramTubeSupport.integralCorrection (Y : MA) : MA :=
  1 + ((2 : A) * π) • integralRoot K L Y

theorem GramTubeSupport.integralCorrection_map (Y : MA) :
    J (integralCorrection K L Y) =
      gramTubeCorrection hna (ιA π) (uniformizer_norm_lt_one K) (J δ) (J Y) := by
  rw [integralCorrection, gramTubeCorrection, map_add, map_one]
  congr 1

private theorem integralCorrection_unit (Y : MA) :
    IsUnit (integralCorrection K L Y).det := by
  let ρ := IsLocalRing.residue A
  have hπ : ρ π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((IsLocalRing.mem_maximalIdeal _).mpr (base K).uniformizer_irreducible.not_isUnit)
  have hzero : ρ.mapMatrix (((2 : A) * π) • integralRoot K L Y) = 0 := by
    ext i k
    change ρ (((2 : A) * π) * integralRoot K L Y i k) = 0
    rw [map_mul, map_mul, hπ, mul_zero, zero_mul]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
  change ρ (integralCorrection K L Y).det ≠ 0
  rw [RingHom.map_det, integralCorrection, map_add, map_one, hzero, add_zero, Matrix.det_one]
  exact one_ne_zero

theorem GramTubeSupport.gramTubeCorrection_square (Y : MA)
    (hy : gramTubeNormalizedError (ιA π) (J δ) (J Y) ∈ closedBall 0 1) :
    let R := integralCorrection K L Y
    J (R * R) = 1 + (J δ)⁻¹ * J Y := by
  intro R
  let S := J δ
  let p := ιA π
  let W := gramTubeNormalizedError p S (J Y)
  let U := squareStepRoot hna p (uniformizer_norm_lt_one K) W
  have h4p : (4 : K) * p ≠ 0 := mul_ne_zero (by norm_num) (uniformizer_ne_zero K)
  have heval : squareStep p U = W :=
    (squareStepRoot_spec hna p (uniformizer_norm_lt_one K) hy).2
  rw [map_mul, integralCorrection_map]
  change (1 + ((2 : K) * p) • U) * (1 + ((2 : K) * p) • U) = 1 + S⁻¹ * J Y
  calc
    _ = 1 + ((4 : K) * p) • squareStep p U := by
      simp only [squareStep, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul]
      module
    _ = _ := by
      rw [heval]
      change 1 + ((4 : K) * p) • (((4 : K) * p)⁻¹ • (S⁻¹ * J Y)) = _
      rw [smul_smul, mul_inv_cancel₀ h4p, one_smul]

private theorem integralCorrection_gram (Y : MA) (hY : Y.transpose = Y)
    (hy : gramTubeNormalizedError (ιA π) (J δ) (J Y) ∈ closedBall 0 1) :
    let R := integralCorrection K L Y
    R.transpose * δ * R = δ + Y := by
  let S := J δ
  let p := ιA π
  let W := gramTubeNormalizedError p S (J Y)
  have hS : S.transpose = S := by
    change ((δ).map ιA).transpose = (δ).map ιA
    rw [← Matrix.transpose_map, L.gram_symmetric]
  have hYF : (J Y).transpose = J Y := by
    change (Y.map ιA).transpose = Y.map ιA
    rw [← Matrix.transpose_map, hY]
  have hSW : S * W = ((4 : K) * p)⁻¹ • J Y := by
    change S * (((4 : K) * p)⁻¹ • (S⁻¹ * J Y)) = _
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ (fieldGram_det_unit K L)]
  have hAdj : W.transpose * S = S * W := by
    have h := congrArg Matrix.transpose hSW
    simp only [Matrix.transpose_mul, hS, Matrix.transpose_smul, hYF] at h
    exact h.trans hSW.symm
  have h4p : (4 : K) * p ≠ 0 := mul_ne_zero (by norm_num) (uniformizer_ne_zero K)
  have hGram := squareStepRoot_gram hna p (uniformizer_norm_lt_one K) S W hy hAdj
  change (gramTubeCorrection hna p (uniformizer_norm_lt_one K) S (J Y)).transpose *
    S * gramTubeCorrection hna p (uniformizer_norm_lt_one K) S (J Y) =
      S + ((4 : K) * p) • (S * W) at hGram
  intro R
  apply mapMatrix_inj K
  rw [map_mul, map_mul, map_add]
  change (J R).transpose * S * J R = S + J Y
  rw [integralCorrection_map]
  simpa only [hSW, smul_smul, mul_inv_cancel₀ h4p, one_smul] using hGram

theorem GramTubeSupport.mapMatrix_inverse (T : MA) (hT : IsUnit T.det) : J (T⁻¹) = (J T)⁻¹ := by
  have hJF : IsUnit (J T).det := by
    rw [← RingHom.map_det]
    exact hT.map ιA
  have hLeft : J (T⁻¹) * J T = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hT, map_one]
  exact left_inv_eq_right_inv hLeft (Matrix.mul_nonsing_inv _ hJF)

private theorem matrixEmbedding : Topology.IsEmbedding (J : MA → MK) := by
  change Topology.IsEmbedding (fun X : MA => X.map (Subtype.val : A → K))
  exact Topology.IsEmbedding.subtypeVal.matrix_map

variable {b r : ℕ}
local notation "TubeDepth" => (b + 2 * e + 1 ≤ r)

abbrev GramTubeSupport.gramInverseBound (b : ℕ) : Prop :=
  ∀ i k : Fin n, (ιA π) ^ b * (J δ)⁻¹ i k ∈ (Integers K : Set K)

def GramTubeSupport.errorInTube (X : DyadicGramTube K L r) : DyadicGramErrors K (n := n) r :=
  ⟨upperError K L X.val, fun q => X.property q.1.1 q.1.2⟩

set_option maxHeartbeats 800000 in
theorem GramTubeSupport.normalizedCompletion_mem (hDepth : TubeDepth) (hInv : gramInverseBound K L b)
    (y : DyadicGramErrors K (n := n) r) :
    gramTubeNormalizedError (ιA π) (J δ) (J (BasedLattice.gramSymmOfUpper y.val)) ∈
      closedBall 0 1 := by
  let Y : MA := BasedLattice.gramSymmOfUpper y.val
  have hY : ∀ i k : Fin n, Y i k ∈ I ^ r := completion_mem K y
  change gramTubeNormalizedError (ιA π) (J δ) (J Y) ∈ closedBall 0 1
  exact normalizedError_mem K L Y (b := b) (r := r) hDepth hInv hY

def GramTubeSupport.correctionBall (y : DyadicGramErrors K (n := n) r) : MA :=
  integralCorrection K L (BasedLattice.gramSymmOfUpper y.val)

set_option maxHeartbeats 800000 in
private theorem correctionBall_gram (hDepth : TubeDepth) (hInv : gramInverseBound K L b)
    (y : DyadicGramErrors K (n := n) r) :
    (correctionBall K L y).transpose * δ * correctionBall K L y =
      δ + BasedLattice.gramSymmOfUpper y.val :=
  integralCorrection_gram K L (BasedLattice.gramSymmOfUpper y.val)
    (BasedLattice.gramSymmOfUpper_isSymm y.val)
    (normalizedCompletion_mem K L (b := b) (r := r) hDepth hInv y)

theorem GramTubeSupport.correctionBall_unit (y : DyadicGramErrors K (n := n) r) :
    IsUnit (correctionBall K L y).det :=
  integralCorrection_unit K L (BasedLattice.gramSymmOfUpper y.val)

private theorem productError (hDepth : TubeDepth) (hInv : gramInverseBound K L b)
    (g : DyadicGramIsometries K L) (y : DyadicGramErrors K (n := n) r) :
    gramError δ (g.val * correctionBall K L y) =
      BasedLattice.gramSymmOfUpper y.val := by
  let R := correctionBall K L y
  change (g.val * R).transpose * δ * (g.val * R) - δ = _
  rw [Matrix.transpose_mul]
  have h : R.transpose * g.val.transpose * δ * (g.val * R) =
      R.transpose * (g.val.transpose * δ * g.val) * R := by simp only [mul_assoc]
  rw [h, g.property, correctionBall_gram K L hDepth hInv y]
  abel

private theorem projectionGram (hDepth : TubeDepth) (hInv : gramInverseBound K L b)
    (X : DyadicGramTube K L r) :
    let R := correctionBall K L (errorInTube K L X)
    (X.val * R⁻¹).transpose * δ * (X.val * R⁻¹) = δ := by
  intro R
  have hUnit : IsUnit R.det := correctionBall_unit K L (errorInTube K L X)
  have hError := correctionBall_gram K L hDepth hInv (errorInTube K L X)
  change R.transpose * δ * R = δ + BasedLattice.gramSymmOfUpper
    (upperError K L X.val) at hError
  rw [completion_upperError] at hError
  have hGram : R.transpose * δ * R = X.val.transpose * δ * X.val := by
    rw [hError]
    unfold gramError
    abel
  rw [Matrix.transpose_mul]
  calc
    _ = (R⁻¹).transpose * (X.val.transpose * δ * X.val) * R⁻¹ := by simp only [mul_assoc]
    _ = (R⁻¹).transpose * (R.transpose * δ) := by
      rw [← hGram, mul_assoc (R⁻¹).transpose, Matrix.mul_nonsing_inv_cancel_right _ _ hUnit]
    _ = δ := by
      rw [← mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hUnit,
        Matrix.transpose_one, one_mul]

private theorem correctionBall_continuous :
    Continuous (correctionBall K L (r := r)) := by
  let Y : DyadicGramErrors K (n := n) r → MK :=
    fun y => J (BasedLattice.gramSymmOfUpper y.val)
  have hY : Continuous Y := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    change Continuous (fun y : DyadicGramErrors K (n := n) r =>
      ιA (BasedLattice.gramSymmOfUpper y.val i k))
    simp only [BasedLattice.gramSymmOfUpper, Matrix.of_apply]
    split
    · exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
    · exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
  apply (matrixEmbedding K (n := n)).continuous_iff.mpr
  have heq : J ∘ correctionBall K L (r := r) =
      gramTubeCorrection hna (ιA π) (uniformizer_norm_lt_one K) (J δ) ∘ Y :=
    funext fun y => integralCorrection_map K L (BasedLattice.gramSymmOfUpper y.val)
  rw [heq]
  exact (gramTubeCorrection_continuous hna (ιA π) (uniformizer_norm_lt_one K) (J δ)).comp hY

private theorem errorInTube_continuous : Continuous (errorInTube K L (r := r)) := by
  apply Continuous.subtype_mk
  have hval : Continuous (fun X : DyadicGramTube K L r => X.val) := continuous_subtype_val
  have herr : Continuous (fun X : DyadicGramTube K L r => gramError δ X.val) :=
    ((hval.matrix_transpose.matrix_mul continuous_const).matrix_mul hval).sub continuous_const
  exact continuous_pi fun q => (continuous_apply q.1.2).comp
    ((continuous_apply q.1.1).comp herr)

private theorem correctionBall_inverse_continuous :
    Continuous (fun y : DyadicGramErrors K (n := n) r => (correctionBall K L y)⁻¹) := by
  apply (matrixEmbedding K (n := n)).continuous_iff.mpr
  have heq : J ∘ (fun y : DyadicGramErrors K (n := n) r => (correctionBall K L y)⁻¹) =
      fun y => (J (correctionBall K L y))⁻¹ :=
    funext fun y => mapMatrix_inverse K _ (correctionBall_unit K L y)
  rw [heq]
  have hc := (matrixEmbedding K (n := n)).continuous.comp (correctionBall_continuous K L (r := r))
  apply continuous_iff_continuousAt.mpr
  intro y
  have hi : ContinuousAt (Inv.inv : MK → MK) (J (correctionBall K L y)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by
      rw [← RingHom.map_det]
      exact ((correctionBall_unit K L y).map ιA).ne_zero)
  exact hi.comp' (f := fun z : DyadicGramErrors K (n := n) r => J (correctionBall K L z))
    (x := y) hc.continuousAt

set_option maxHeartbeats 800000 in
/-- Every matrix in the tube has unique coordinates on the isometry group
and the upper Gram error ball. The inverse multiplies the isometry by the
selected integral correction. -/
def dyadicGramTubeProduct (hDepth : TubeDepth) (hInv : gramInverseBound K L b) :
    DyadicGramTube K L r ≃ₜ (DyadicGramIsometries K L × DyadicGramErrors K (n := n) r) := by
  let R := correctionBall K L (r := r)
  let y := errorInTube K L (r := r)
  let f (X : DyadicGramTube K L r) : DyadicGramIsometries K L × DyadicGramErrors K (n := n) r :=
    (⟨X.val * (R (y X))⁻¹, projectionGram K L hDepth hInv X⟩, y X)
  let g (z : DyadicGramIsometries K L × DyadicGramErrors K (n := n) r) : DyadicGramTube K L r :=
    ⟨z.1.val * R z.2, fun i k => by
      change gramError δ (z.1.val * R z.2) i k ∈ I ^ r
      rw [productError K L hDepth hInv z.1 z.2]
      exact completion_mem K z.2 i k⟩
  refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩
  · intro X
    apply Subtype.ext
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (correctionBall_unit K L (y X))
  · rintro ⟨a, v⟩
    have hv : y (g (a, v)) = v := by
      apply Subtype.ext
      funext q
      change gramError δ (a.val * R v) q.1.1 q.1.2 = v.val q
      rw [productError K L hDepth hInv a v]
      exact BasedLattice.gramSymmOfUpper_upper v.val q
    apply Prod.ext
    · apply Subtype.ext
      change a.val * R v * (R (y (g (a, v))))⁻¹ = a.val
      rw [hv]
      exact Matrix.mul_nonsing_inv_cancel_right _ _ (correctionBall_unit K L v)
    · exact hv
  · have hy := errorInTube_continuous K L (r := r)
    exact ((continuous_subtype_val.matrix_mul
      ((correctionBall_inverse_continuous K L (r := r)).comp hy)).subtype_mk _).prodMk hy
  · exact ((continuous_subtype_val.comp continuous_fst).matrix_mul
      ((correctionBall_continuous K L (r := r)).comp continuous_snd)).subtype_mk _

/-- The second coordinate is precisely the upper-entry Gram error. -/
public theorem dyadicGramTubeProduct_error
    (hDepth : TubeDepth) (hInv : gramInverseBound K L b)
    (X : DyadicGramTube K L r) (q : Upper) :
    (dyadicGramTubeProduct K L hDepth hInv X).2.val q =
      (X.val.transpose * δ * X.val - δ) q.1.1 q.1.2 := rfl

end FiniteExtension
end LocalDensityMass.Manuscript.Section08
