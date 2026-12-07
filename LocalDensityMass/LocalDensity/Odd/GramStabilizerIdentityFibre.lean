import LocalDensityMass.LocalDensity.Odd.GramStabilizerSuccessor

/-! The divided stabilizer identity fibre in strict upper coordinates. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private abbrev successorIdeal (m : ℕ) := RingHom.ker (congruenceSucc π m).toRingHom

private theorem dividedGram_identity_add {m : ℕ} (hm : 0 < m)
    (Z : J.BlockCoordinates (CongruenceRing π (m + 1)))
    (hZ : J.BlockEntriesIn (successorIdeal (π := π) m) Z) :
    J.dividedGram (J.blockIdentity + Z) = J.originalDividedGram + J.dividedDifferential Z := by
  have h := J.gramPullback_squareZeroIdeal (congruenceSucc_ker_sq π hm) 0 Z
    (fun _ _ _ _ => Ideal.zero_mem _) hZ
  simpa only [add_zero, J.gramPullback_originalDividedGram] using h

private theorem reduction_identity_add {m : ℕ}
    (Z : J.BlockCoordinates (CongruenceRing π (m + 1)))
    (hZ : J.BlockEntriesIn (successorIdeal (π := π) m) Z) :
    J.mapBlocks (congruenceSucc π m) (J.blockIdentity + Z) = J.blockIdentity := by
  let f := congruenceSucc π m
  funext i j
  ext a b
  have hz : f (Z i j a b) = 0 := hZ i j a b
  change f ((J.blockIdentity : J.BlockCoordinates (CongruenceRing π (m + 1))) i j a b +
    Z i j a b) = _
  rw [map_add, hz, add_zero]
  exact congrArg (fun S : J.BlockCoordinates (CongruenceRing π m) => S i j a b)
    (J.map_blockIdentity f)

private theorem unit_identity_add {m : ℕ} (hm : 0 < m)
    (Z : J.BlockCoordinates (CongruenceRing π (m + 1)))
    (hZ : J.BlockEntriesIn (successorIdeal (π := π) m) Z) :
    IsUnit (J.weightedUnitDet (J.blockIdentity + Z)) := by
  let f := congruenceSucc π m
  let I := successorIdeal (π := π) m
  have hf : Function.Surjective f :=
    Ideal.Quotient.factor_surjective
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ m)))
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) hf
  have hc : e.toAlgHom.comp (Ideal.Quotient.mkₐ A I) = f := by ext a; rfl
  let W := J.blockIdentity + Z
  have hu : IsUnit (f (J.weightedUnitDet W)) := by
    rw [J.map_weightedUnitDet, J.reduction_identity_add Z hZ]
    exact J.isGramStabilizer_blockIdentity.1
  apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, congruenceSucc_ker_sq π hm⟩).mp
  have hcoeff : e ((Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W)) =
      f (J.weightedUnitDet W) :=
    congrArg (fun g : CongruenceRing π (m + 1) →ₐ[A] CongruenceRing π m =>
      g (J.weightedUnitDet W)) hc
  have he : IsUnit (e ((Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W))) :=
    hcoeff.symm ▸ hu
  have h := IsUnit.map e.symm.toRingHom he
  change IsUnit (e.symm (e ((Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W)))) at h
  have hround : e.symm (e ((Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W))) =
      (Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W) := e.symm_apply_apply _
  change IsUnit ((Ideal.Quotient.mkₐ A I) (J.weightedUnitDet W))
  exact hround ▸ h

private theorem sub_identity_entries {m : ℕ}
    (U : J.BlockCoordinates (CongruenceRing π (m + 1)))
    (hU : J.mapBlocks (congruenceSucc π m) U = J.blockIdentity) :
    J.BlockEntriesIn (successorIdeal (π := π) m) (U - J.blockIdentity) := by
  let f := congruenceSucc π m
  intro i j a b
  have h := congrArg (fun S : J.BlockCoordinates (CongruenceRing π m) => S i j a b)
    (hU.trans (J.map_blockIdentity f).symm)
  change f (U i j a b - J.blockIdentity i j a b) = 0
  rw [map_sub, show f (U i j a b) = f (J.blockIdentity i j a b) from h, sub_self]

/-- At a positive successor, subtraction of the identity recovers
the kernel-valued arrays killed by the divided differential. -/
def gramStabilizerIdentityFibreEquivTangent {m : ℕ} (hm : 0 < m) :
    {Y // J.gramStabilizerSucc m Y = ⟨J.blockIdentity, J.isGramStabilizer_blockIdentity⟩} ≃
    {Z : J.BlockCoordinates (CongruenceRing π (m + 1)) //
      J.BlockEntriesIn (successorIdeal (π := π) m) Z ∧ J.dividedDifferential Z = 0} := by
  refine
    { toFun := fun Y => ⟨Y.val.val - J.blockIdentity,
          J.sub_identity_entries _ (congrArg Subtype.val Y.property), ?_⟩
      invFun := fun Z => ⟨⟨J.blockIdentity + Z.val, J.unit_identity_add hm Z.val Z.property.1,
          ?_⟩, Subtype.ext (J.reduction_identity_add Z.val Z.property.1)⟩
      left_inv := ?_
      right_inv := ?_ }
  · let U := Y.val.val
    have h := J.dividedGram_identity_add hm (U - J.blockIdentity)
      (J.sub_identity_entries U (congrArg Subtype.val Y.property))
    have hU : J.blockIdentity + (U - J.blockIdentity) = U := by abel
    rw [hU, Y.val.property.2] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · rw [J.dividedGram_identity_add hm Z.val Z.property.1, Z.property.2, add_zero]
  · intro Y
    apply Subtype.ext
    apply Subtype.ext
    change J.blockIdentity + (Y.val.val - J.blockIdentity) = Y.val.val
    abel
  · intro Z
    apply Subtype.ext
    change J.blockIdentity + Z.val - J.blockIdentity = Z.val
    abel

/-- Strict upper pairs ordered by the labels of the integral basis. -/
abbrev StabilizerStrictUpperPair :=
  {p : J.EntryIndex // p.1.2.val < p.2.2.val}

private theorem label_injective :
    Function.Injective (fun a : J.GroupedIndex => a.2.val) :=
  (Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).injective

section Skew

variable {R : Type*} [CommRing R] [Algebra A R]

private def rowUnit (a : J.GroupedIndex) : Rˣ :=
  Units.map (algebraMap A R).toMonoidHom (J.unit a.2.val)

private theorem differential_entry (Z : J.BlockCoordinates R) (a b : J.GroupedIndex) :
    J.blockEntries (J.dividedDifferential Z) (a, b) =
      (J.rowUnit (R := R) a : R) * J.blockEntries Z (a, b) +
      (J.rowUnit (R := R) b : R) * J.blockEntries Z (b, a) := by
  have hd (i : J.ScaleIndex) :
      J.normalizedGramOver R i = Matrix.diagonal (fun c => (J.rowUnit (R := R) ⟨i, c⟩ : R)) := by
    ext x y
    by_cases h : x = y <;> simp [normalizedGramOver, normalizedGram, rowUnit, h]
  simp only [blockEntries, J.dividedDifferential_apply, hd, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  ac_rfl

private abbrev SkewEntries (I : Ideal R) :=
  {S : J.GroupedIndex → J.GroupedIndex → I //
    ∀ a b, (S a b : R) + (S b a : R) = 0}

private def tangentEquivSkew (I : Ideal R) :
    {Z : J.BlockCoordinates R // J.BlockEntriesIn I Z ∧ J.dividedDifferential Z = 0} ≃
      J.SkewEntries I := by
  let row (a : J.GroupedIndex) := J.rowUnit (R := R) a
  let normalize (Z : J.BlockCoordinates R) (hZ : J.BlockEntriesIn I Z)
      (a b : J.GroupedIndex) : I :=
    ⟨(row a : R) * J.blockEntries Z (a,b), I.mul_mem_left _ (hZ a.1 b.1 a.2 b.2)⟩
  let denormalize (S : J.GroupedIndex → J.GroupedIndex → I) : J.BlockCoordinates R :=
    fun i j a b => (↑((row ⟨i,a⟩)⁻¹) : R) * (S ⟨i,a⟩ ⟨j,b⟩ : R)
  refine
    { toFun := fun Z => ⟨normalize Z.val Z.property.1, ?_⟩
      invFun := fun S => ⟨denormalize S.val, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a b
    change (row a : R) * J.blockEntries Z.val (a,b) +
      (row b : R) * J.blockEntries Z.val (b,a) = 0
    rw [← J.differential_entry, Z.property.2]
    rfl
  · intro i j a b
    exact I.mul_mem_left _ (S.val ⟨i,a⟩ ⟨j,b⟩).property
  · funext i j
    ext a b
    change J.blockEntries (J.dividedDifferential (denormalize S.val)) (⟨i,a⟩,⟨j,b⟩) = 0
    rw [J.differential_entry]
    simpa only [blockEntries, denormalize, row, ← mul_assoc, Units.mul_inv, one_mul] using
      S.property ⟨i,a⟩ ⟨j,b⟩
  · intro Z
    apply Subtype.ext
    funext i j
    ext a b
    change (↑((row ⟨i,a⟩)⁻¹) : R) * ((row ⟨i,a⟩ : R) * Z.val i j a b) = _
    rw [← mul_assoc, Units.inv_mul, one_mul]
  · intro S
    apply Subtype.ext
    funext a b
    apply Subtype.ext
    change (row a : R) * (↑((row a)⁻¹) * (S.val a b : R)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]

private def skewEquivStrictUpper (I : Ideal R) (htwo : IsUnit (2 : A)) :
    J.SkewEntries I ≃ (J.StabilizerStrictUpperPair → I) := by
  let entry (v : J.StabilizerStrictUpperPair → I) (a b : J.GroupedIndex) : I :=
    if hab : a.2.val < b.2.val then v ⟨(a,b),hab⟩
    else if hba : b.2.val < a.2.val then -v ⟨(b,a),hba⟩ else 0
  refine
    { toFun := fun S p => S.val p.val.1 p.val.2
      invFun := fun v => ⟨entry v, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a b
    rcases lt_trichotomy a.2.val b.2.val with hab | hab | hba
    · simp [entry, hab, not_lt_of_ge hab.le]
    · simp [entry, hab]
    · simp [entry, hba, not_lt_of_ge hba.le]
  · intro S
    apply Subtype.ext
    funext a b
    apply Subtype.ext
    rcases lt_trichotomy a.2.val b.2.val with hab | hab | hba
    · simp [entry, hab]
    · have hEq := J.label_injective hab
      subst b
      have hd := S.property a a
      rw [← two_mul] at hd
      have hu : IsUnit (2 : R) := by simpa only [map_ofNat] using IsUnit.map (algebraMap A R) htwo
      have hz : (S.val a a : R) = 0 := hu.mul_left_cancel (hd.trans (mul_zero _).symm)
      simp [entry, hz]
    · have hs := eq_neg_of_add_eq_zero_left (S.property a b)
      simp [entry, hba, not_lt_of_ge hba.le, hs]
  · intro v
    funext p
    exact dite_eq_left p.property

end Skew

/-- The full positive successor identity fibre has one first quotient
digit per strict upper pair. -/
def gramStabilizerIdentityFibreEquivStrictUpper (hπ : π ≠ 0) (htwo : IsUnit (2 : A))
    {m : ℕ} (hm : 0 < m) :
    {Y // J.gramStabilizerSucc m Y = ⟨J.blockIdentity, J.isGramStabilizer_blockIdentity⟩} ≃
      (J.StabilizerStrictUpperPair → CongruenceRing π 1) :=
  (J.gramStabilizerIdentityFibreEquivTangent hm).trans
    ((J.tangentEquivSkew (successorIdeal (π := π) m)).trans
      ((J.skewEquivStrictUpper _ htwo).trans
        (Equiv.piCongrRight fun _ => (congruenceSuccKernelEquiv hπ m).symm)))

/-- Every prescribed fibre has one freely chosen residue digit per strict upper pair. -/
theorem gramStabilizerSuccFibre_card
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {m : ℕ} (hm : 0 < m)
    (X : {X : J.BlockCoordinates (CongruenceRing π m) // J.IsGramStabilizer X}) :
    Nat.card {Y // J.gramStabilizerSucc m Y = X} =
      LocalDensityMass.Hanke.DVR.q A ^ Nat.card J.StabilizerStrictUpperPair := by
  classical
  let _ : Fintype J.StabilizerStrictUpperPair := Fintype.ofFinite _
  rw [Nat.card_congr ((J.gramStabilizerSuccFibreEquiv htwo hm X).symm.trans
    (J.gramStabilizerIdentityFibreEquivStrictUpper hπ.ne_zero htwo hm)), Nat.card_fun,
    LocalDensityMass.Hanke.DVR.card_quot_pow π hπ, pow_one, Nat.card_eq_fintype_card]

end LocalDensity.Odd.JordanBasis
