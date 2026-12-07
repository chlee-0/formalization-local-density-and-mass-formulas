import LocalDensityMass.Foundations.LatticeTheory.NormedDyadicField
import LocalDensityMass.Invariants.InvariantTopNormalization
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! The Haar modulus of a single scalar on the Cho determinant line. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Function Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace LocalDensityMass.NormedDyadicField

universe u

variable {F κ : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [CharZero F] [Field κ] [Fintype κ] [CharP κ 2]

local notation "A" => Integers F
local instance scalarHaar_integerDVR : IsDiscreteValuationRing A := (integer_facts F).2.1

/-- For the valuation integers, the additive Haar scaling character
of multiplication by a nonzero field element is the residue cardinality
to the negative of its signed valuation. -/
theorem distribHaarChar_eq_residue_zpow (D : DyadicBase A κ) (a : Fˣ) (v : ℤ)
    (hv : DVR.value D.uniformizer D.uniformizer_irreducible (a : F) = (v : WithTop ℤ)) :
    distribHaarChar F a = (Nat.card κ : ℝ≥0) ^ (-v) := by
  classical
  borelize F
  let O : Set F := (A : Set F)
  have hc : IsCompact O := by
    have h : O = Metric.closedBall 0 1 := by
      ext x
      change x ∈ A ↔ x ∈ Metric.closedBall (0 : F) 1
      simpa only [Metric.mem_closedBall, dist_zero_right] using integer_mem_iff F x
    rw [h]
    exact isCompact_closedBall _ _
  have hi : (interior O).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : F) zero_lt_one) ?_
    intro x hx
    apply (integer_mem_iff F x).mpr
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < 1).le
  let K : PositiveCompacts F := ⟨⟨O, hc⟩, hi⟩
  let μ := addHaarMeasure K
  have hmass : μ O = 1 := addHaarMeasure_self
  let p : Fˣ := Units.mk0 (algebraMap A F D.uniformizer)
    (fun h => D.uniformizer_irreducible.ne_zero
      ((IsFractionRing.injective A F) (h.trans (map_zero _).symm)))
  have hunit (u : Aˣ) : distribHaarChar F (Units.map (algebraMap A F).toMonoidHom u) = 1 := by
    let g := Units.map (algebraMap A F).toMonoidHom u
    have hg : g • O = O := by
      ext x
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mul_mem (u : A).property hy
      · intro hx
        refine ⟨((↑(u⁻¹ : Aˣ) : A) * (⟨x, hx⟩ : A) : A), ?_, ?_⟩
        · exact mul_mem (↑(u⁻¹ : Aˣ) : A).property hx
        · change (g : F) * (((g⁻¹ : Fˣ) : F) * x) = x
          rw [← mul_assoc]
          simp
    exact ENNReal.coe_injective (by simpa only [hmass, mul_one, hg, ENNReal.coe_one] using
      (distribHaarChar_mul μ g O))
  have hp : distribHaarChar F p = (Nat.card κ : ℝ≥0)⁻¹ := by
    choose w hw using D.reduction_surjective
    let C (b : κ) := (fun x : F => -(w b : F) + x) ⁻¹' (p • O)
    have hScale : Continuous (fun x : F => p • x) := by
      change Continuous (fun x : F => (p : F) * x)
      exact continuous_const.mul continuous_id
    have hP : IsCompact (p • O) := hc.image hScale
    have hmeas (b : κ) : MeasurableSet (C b) :=
      hP.isClosed.measurableSet.preimage (continuous_const.add continuous_id).measurable
    have hsubset (b : κ) : C b ⊆ O := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_smul_set.mp hx
      change (D.uniformizer : F) * y = -(w b : F) + x at hxy
      have heq : x = (w b : F) + (D.uniformizer : F) * y := by
        rw [hxy]
        simp
      rw [heq]
      exact add_mem (w b).property (mul_mem D.uniformizer.property hy)
    have hlabel (a : A) (b : κ) : (a : F) ∈ C b ↔ D.reduction a = b := by
      change -(w b : F) + (a : F) ∈ p • O ↔ _
      rw [Set.mem_smul_set]
      have hker : RingHom.ker D.reduction = Ideal.span {D.uniformizer} :=
        D.reduction_kernel
      constructor
      · rintro ⟨y, hy, h⟩
        change (D.uniformizer : F) * y = -(w b : F) + (a : F) at h
        have he : a - w b = D.uniformizer * (⟨y, hy⟩ : A) := by
          apply Subtype.ext
          change (a : F) - (w b : F) = (D.uniformizer : F) * y
          simpa only [sub_eq_add_neg, add_comm] using h.symm
        have hmem : a - w b ∈ RingHom.ker D.reduction := by
          rw [hker, Ideal.mem_span_singleton]
          exact ⟨⟨y, hy⟩, he⟩
        have hz := RingHom.mem_ker.mp hmem
        exact sub_eq_zero.mp (by simpa only [map_sub, hw] using hz)
      · intro h
        have hmem : a - w b ∈ RingHom.ker D.reduction :=
          RingHom.mem_ker.mpr (by rw [map_sub, h, hw, sub_self])
        rw [hker, Ideal.mem_span_singleton] at hmem
        obtain ⟨y, hy⟩ := hmem
        refine ⟨y, y.property, ?_⟩
        change (D.uniformizer : F) * (y : F) = -(w b : F) + (a : F)
        have hval := congrArg (fun t : A => (t : F)) hy.symm
        change (D.uniformizer : F) * (y : F) = (a : F) - (w b : F) at hval
        simpa only [sub_eq_add_neg, add_comm] using hval
    have hdisjoint : Pairwise (Disjoint on C) := by
      intro b c hbc
      refine Set.disjoint_left.mpr fun x hb hcx => hbc ?_
      let a : A := ⟨x, hsubset b hb⟩
      exact ((hlabel a b).mp hb).symm.trans ((hlabel a c).mp hcx)
    have hwhole : (⋃ b, C b) = O := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
        exact hsubset b hb
      · intro hx
        let a : A := ⟨x, hx⟩
        exact Set.mem_iUnion.mpr ⟨D.reduction a, (hlabel a _).mpr rfl⟩
    have hC (b : κ) : μ (C b) = μ (p • O) := measure_preimage_add _ _ _
    have hcount : μ (p • O) * (Nat.card κ : ℝ≥0∞) = 1 := by
      calc
        μ (p • O) * (Nat.card κ : ℝ≥0∞) = ∑' b, μ (C b) := by
          simp only [hC, tsum_fintype, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
        _ = μ (⋃ b, C b) := (measure_iUnion hdisjoint hmeas).symm
        _ = 1 := by rw [hwhole, hmass]
    have hchar : (distribHaarChar F p : ℝ≥0∞) = μ (p • O) := by
      simpa only [hmass, mul_one] using distribHaarChar_mul μ p O
    apply ENNReal.coe_injective
    rw [hchar, ENNReal.coe_inv (by exact_mod_cast (Nat.card_pos (α := κ)).ne')]
    exact ENNReal.eq_inv_of_mul_eq_one_left hcount
  obtain ⟨k, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      D.uniformizer_irreducible a.ne_zero
  have hunitValue : DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F (u : A)) = 0 := by
    simpa using DVR.value_unit_mul_pow (F := F) D.uniformizer D.uniformizer_irreducible u 0
  have hk : DVR.value D.uniformizer D.uniformizer_irreducible (a : F) = (k : WithTop ℤ) := by
    rw [hu, Units.smul_def, Algebra.smul_def, DVR.value_mul, hunitValue,
      DVR.value_uniformizer_zpow, zero_add]
  have he : a = Units.map (algebraMap A F).toMonoidHom u * p ^ k := by
    apply Units.ext
    simpa [p, Units.smul_def, Algebra.smul_def] using hu
  rw [← WithTop.coe_inj.mp (hk.symm.trans hv), he, map_mul, map_zpow,
    hunit, hp, one_mul, inv_zpow, zpow_neg]

end LocalDensityMass.NormedDyadicField

namespace LocalDensityMass.BasedLattice

universe u

variable {F κ : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [CharZero F] [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

local notation "A" => NormedDyadicField.Integers F
local instance scalarHaar_receiverDVR : IsDiscreteValuationRing A :=
  (NormedDyadicField.integer_facts F).2.1

variable [IsAdicComplete (IsLocalRing.maximalIdeal (NormedDyadicField.Integers F))
  (NormedDyadicField.Integers F)]

/-- The inverse scalar from the Cho invariant generator to the ambient determinant
has additive Haar modulus `q^N`. This is the scaling of one determinant-line
coefficient. -/
theorem ambientRelativeScalar_inv_haarModulus
    (L : BasedLattice A F n) (D : DyadicBase A κ)
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    distribHaarChar F (Units.mk0 (L.ambientRelativeScalar D m hm)⁻¹
      (inv_ne_zero (L.ambientRelativeDeterminant_value D m hm).1)) =
      (Nat.card κ : ℝ≥0) ^ (L.physicalLatticeExponent D) := by
  rw [NormedDyadicField.distribHaarChar_eq_residue_zpow D _ _
    (L.ambientRelativeScalar_inv_value D m hm), neg_neg]

end LocalDensityMass.BasedLattice
