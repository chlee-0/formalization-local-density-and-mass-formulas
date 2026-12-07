import LocalDensityMass.LocalDensity.Odd.GramStabilizerLift
import LocalDensityMass.LocalDensity.Odd.WeightedGramScalarFibres

/-! Positive successor reduction for the divided Gram stabilizer. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd

variable {A : Type*} [CommRing A]

/-- The literal reduction between two successive principal-power quotients. -/
def congruenceSucc (π : A) (m : ℕ) :
    CongruenceRing π (m + 1) →ₐ[A] CongruenceRing π m :=
  Ideal.Quotient.factorₐ A
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ m)))

private theorem congruenceSucc_surjective (π : A) (m : ℕ) :
    Function.Surjective (congruenceSucc π m) :=
  Ideal.Quotient.factor_surjective
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ m)))

private theorem congruenceSucc_ker_eq (π : A) (m : ℕ) :
    RingHom.ker (congruenceSucc π m).toRingHom =
      (Ideal.span {π ^ m}).map (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)})) := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {π ^ m}) a = 0 ↔
    Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) a ∈
      (Ideal.span {π ^ m}).map (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}))
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change a ∈ Ideal.span {π ^ m} ↔ a ∈
    ((Ideal.span {π ^ m}).map (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}))).comap
      (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}))
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change a ∈ Ideal.span {π ^ m} ↔ a ∈
    Ideal.span {π ^ m} ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}))
  rw [Ideal.mk_ker,
    sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ m)))]

/-- At a positive successor the entire reduction kernel has square zero. -/
theorem congruenceSucc_ker_sq (π : A) {m : ℕ} (hm : 0 < m) :
    RingHom.ker (congruenceSucc π m).toRingHom ^ 2 = 0 := by
  rw [Ideal.zero_eq_bot, congruenceSucc_ker_eq, ← Ideal.map_pow]
  apply (Ideal.map_eq_bot_iff_le_ker _).mpr
  rw [Ideal.mk_ker, Ideal.span_singleton_pow, ← pow_mul]
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (by omega))

private theorem congruenceSucc_mem_ker_iff [IsDomain A] {π : A} (hπ : π ≠ 0)
    (m : ℕ) (x : CongruenceRing π (m + 1)) :
    x ∈ RingHom.ker (congruenceSucc π m).toRingHom ↔
      algebraMap A (CongruenceRing π (m + 1)) π * x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {π ^ m}) a = 0 ↔
    Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) π *
      Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) a = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ', mul_dvd_mul_iff_left hπ]

/-- Multiplication by the complementary power identifies the successor kernel
with the one-digit quotient. -/
def congruenceSuccKernelEquiv [IsDomain A] {π : A} (hπ : π ≠ 0) (m : ℕ) :
    CongruenceRing π 1 ≃ ↥(RingHom.ker (congruenceSucc π m).toRingHom) := by
  refine (congruenceRingPowAnnihilatorEquiv hπ (r := m + 1) (s := 1)
    (Nat.succ_le_succ (Nat.zero_le m))).trans ?_
  apply Equiv.subtypeEquivRight
  intro x
  simpa only [pow_one] using (congruenceSucc_mem_ker_iff hπ m x).symm

namespace JordanBasis

variable {F : Type*} [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  {n : ℕ} {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private theorem map_stabilizer {R T : Type*} [CommRing R] [Algebra A R]
    [CommRing T] [Algebra A T] (f : R →ₐ[A] T) {X : J.BlockCoordinates R}
    (hX : J.IsGramStabilizer X) : J.IsGramStabilizer (J.mapBlocks f X) := by
  refine ⟨?_, ?_⟩
  · rw [← J.map_weightedUnitDet]
    exact IsUnit.map f hX.1
  · rw [← J.map_dividedGram, hX.2]
    simp only [originalDividedGram, J.map_dividedGram, J.map_blockIdentity]

/-- Reduce every divided stabilizer entry to the preceding quotient. -/
def gramStabilizerSucc (m : ℕ) :
    {X : J.BlockCoordinates (CongruenceRing π (m + 1)) // J.IsGramStabilizer X} →
    {X : J.BlockCoordinates (CongruenceRing π m) // J.IsGramStabilizer X} :=
  fun X => ⟨J.mapBlocks (congruenceSucc π m) X.val, J.map_stabilizer _ X.property⟩

/-- The square-zero lift reaches every point at the preceding positive level. -/
theorem gramStabilizerSucc_surjective (htwo : IsUnit (2 : A)) {m : ℕ} (hm : 0 < m) :
    Function.Surjective (J.gramStabilizerSucc m) := by
  intro X
  let f := congruenceSucc π m
  let I := RingHom.ker f.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) (congruenceSucc_surjective π m)
  let Z := J.mapBlocks e.symm.toAlgHom X.val
  obtain ⟨Y, hY, hred⟩ := J.isGramStabilizer_lift I (congruenceSucc_ker_sq π hm) htwo Z
    (J.map_stabilizer _ X.property)
  refine ⟨⟨Y, hY⟩, Subtype.ext ?_⟩
  have hc : e.toAlgHom.comp (Ideal.Quotient.mkₐ A I) = f := by ext a; rfl
  have h := congrArg (J.mapBlocks e.toAlgHom) hred
  funext i j
  ext a b
  have hentry := congrFun (congrFun (congrFun (congrFun h i) j) a) b
  change e ((Ideal.Quotient.mkₐ A I) (Y i j a b)) =
    e (e.symm (X.val i j a b)) at hentry
  rw [e.apply_symm_apply] at hentry
  change ((J.gramStabilizerSucc m ⟨Y, hY⟩).val) i j a b = _
  exact (congrFun (congrArg DFunLike.coe hc) (Y i j a b)).symm.trans hentry

/-- A prescribed successor fibre is identified with the entire identity fibre
by multiplication by a chosen lift and its weighted inverse. -/
def gramStabilizerSuccFibreEquiv (htwo : IsUnit (2 : A)) {m : ℕ} (hm : 0 < m)
    (X : {X : J.BlockCoordinates (CongruenceRing π m) // J.IsGramStabilizer X}) :
    {Y // J.gramStabilizerSucc m Y =
      ⟨J.blockIdentity, J.isGramStabilizer_blockIdentity⟩} ≃
    {Y // J.gramStabilizerSucc m Y = X} := by
  let f := congruenceSucc π m
  let P := Classical.choose (J.gramStabilizerSucc_surjective htwo hm X)
  have hP := Classical.choose_spec (J.gramStabilizerSucc_surjective htwo hm X)
  let Q := Classical.choose (J.isGramStabilizer_exists_inverse P.property)
  obtain ⟨hQ, hPQ, hQP⟩ := Classical.choose_spec (J.isGramStabilizer_exists_inverse P.property)
  have hPval : J.mapBlocks f P.val = X.val := congrArg Subtype.val hP
  refine
    { toFun := fun Y => ⟨⟨J.weightedMul P.val Y.val.val,
          J.isGramStabilizer_mul P.property Y.val.property⟩, Subtype.ext ?_⟩
      invFun := fun Y => ⟨⟨J.weightedMul Q Y.val.val,
          J.isGramStabilizer_mul hQ Y.val.property⟩, Subtype.ext ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hY : J.mapBlocks f Y.val.val = J.blockIdentity := congrArg Subtype.val Y.property
    change J.mapBlocks f (J.weightedMul P.val Y.val.val) = _
    rw [J.map_weightedMul, hPval, hY, J.weightedMul_blockIdentity]
  · have hY : J.mapBlocks f Y.val.val = X.val := congrArg Subtype.val Y.property
    change J.mapBlocks f (J.weightedMul Q Y.val.val) = _
    have h := congrArg (J.mapBlocks f) hQP
    rw [J.map_weightedMul, J.map_blockIdentity, hPval] at h
    rw [J.map_weightedMul, hY, h]
  · intro Y
    apply Subtype.ext
    apply Subtype.ext
    change J.weightedMul Q (J.weightedMul P.val Y.val.val) = _
    rw [← J.weightedMul_assoc, hQP, J.blockIdentity_weightedMul]
  · intro Y
    apply Subtype.ext
    apply Subtype.ext
    change J.weightedMul P.val (J.weightedMul Q Y.val.val) = _
    rw [← J.weightedMul_assoc, hPQ, J.blockIdentity_weightedMul]

end JordanBasis
end LocalDensity.Odd
