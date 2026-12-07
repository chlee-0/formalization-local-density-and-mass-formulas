import LocalDensityMass.LocalDensity.Dyadic.AmbientIntegralIndex
import LocalDensityMass.Foundations.LocalFields.SignedValuation

/-! Haar transport with the signed valuation of the determinant of a field
linear equivalence. -/

noncomputable section

open Set MeasureTheory LocalDensity LocalDensityMass.Hanke
open scoped ENat ENNReal

namespace LocalDensityMass.Manuscript.Section08

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] [DecidableEq ι]
  [ProperSpace K] [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]

private def scaling (c : K) (hc : c ≠ 0) : (ι → K) ≃L[K] (ι → K) :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id K (ι → K)) (c⁻¹ • ContinuousLinearMap.id K (ι → K))
    (fun x => by simp [smul_smul, hc]) (fun x => by simp [smul_smul, hc])

/-- A single integral rescaling gives the exact base-field linear Haar factor. -/
theorem rescaledDerivative_haar
    (A : Subring K) [IsDiscreteValuationRing A] [IsFractionRing A K]
    [Finite (IsLocalRing.ResidueField A)] (hA : IsOpen (A : Set K))
    (π : A) (hπ : Irreducible π) (k : ℕ) (D : (ι → K) ≃L[K] (ι → K))
    (C : Matrix ι ι A)
    (hC : ∀ i j, (C i j : K) = (π : K) ^ k * LinearMap.toMatrix' D.toLinearMap i j)
    (N : ℤ) (hN : LocalDensityMass.DVR.value π hπ (LinearMap.toMatrix' D.toLinearMap).det = N)
    (μ ν : Measure (ι → K)) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hμ : μ (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1)
    (hν : ν (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1) :
    μ.map D = (LocalDensityMass.Hanke.DVR.q A : ℝ≥0∞) ^ N • ν := by
  let P : AddSubgroup (ι → K) := dvrCoordinateLattice A
  have hπK : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let c : (ι → K) ≃L[K] (ι → K) := scaling ((π : K) ^ k) (pow_ne_zero k hπK)
  let E := c.trans D
  let e := E.toContinuousAddEquiv
  have hE : LinearMap.toMatrix' E.toLinearMap =
      (π : K) ^ k • LinearMap.toMatrix' D.toLinearMap := by
    rw [← map_smul]
    congr 1
    apply LinearMap.ext
    intro x
    funext i
    change D (((π : K) ^ k) • x) i = ((π : K) ^ k) * D x i
    rw [map_smul]
    rfl
  have hC' : ∀ i j, (C i j : K) = LinearMap.toMatrix' E.toLinearMap i j := by
    rw [hE]
    exact hC
  have hdet : (algebraMap A K C.det) =
      (π : K) ^ (k * Fintype.card ι) * (LinearMap.toMatrix' D.toLinearMap).det := by
    have hmat : C.map (algebraMap A K) =
        (π : K) ^ k • LinearMap.toMatrix' D.toLinearMap := Matrix.ext hC
    calc
      _ = (C.map (algebraMap A K)).det := RingHom.map_det (algebraMap A K) C
      _ = _ := by rw [hmat, Matrix.det_smul, ← pow_mul]
  let a := (IsDiscreteValuationRing.addVal A C.det).toNat
  have hval := congrArg (LocalDensityMass.DVR.value (F := K) π hπ) hdet
  have hpval : LocalDensityMass.DVR.value (F := K) π hπ ((π : K) ^ (k * Fintype.card ι)) =
      ((k * Fintype.card ι : ℕ) : ℤ) := by
    change LocalDensityMass.DVR.value (F := K) π hπ
      ((algebraMap A K π) ^ (k * Fintype.card ι)) = _
    simpa only [zpow_natCast] using
      (LocalDensityMass.DVR.value_uniformizer_zpow (F := K) π hπ (k * Fintype.card ι : ℕ))
  rw [LocalDensityMass.DVR.value_algebraMap, LocalDensityMass.DVR.value_mul, hpval, hN,
    ← WithTop.coe_add] at hval
  have hfin : IsDiscreteValuationRing.addVal A C.det ≠ ⊤ := by
    intro ht
    rw [ht] at hval
    exact WithTop.top_ne_coe hval
  have ha : (a : ℤ) = (k * Fintype.card ι : ℕ) + N := by
    rw [← ENat.natCast_toNat hfin] at hval
    exact WithTop.coe_injective hval
  obtain ⟨hle, hi⟩ := integralDerivative_index A E C hC'
  change P.map e.toAddEquiv.toAddMonoidHom ≤ P at hle
  change (P.map e.toAddEquiv.toAddMonoidHom).relIndex P = LocalDensityMass.Hanke.DVR.q A ^ a at hi
  letI choFiniteIndex : ((P.map e.toAddEquiv.toAddMonoidHom).addSubgroupOf P).FiniteIndex := by
    apply AddSubgroup.isFiniteRelIndex_iff_finiteIndex.mp
    apply AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
    rw [hi]
    exact pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne'
  have hopen := isOpen_coordinateLattice (ι := ι) A hA
  have hmap := map_addHaar_eq_smul_latticeIndex e μ ν P P hopen hopen hle hμ hν
  rw [hi, Nat.cast_pow] at hmap
  have hdil := map_addHaar_uniformizerPow A hA π hπ k μ hμ
  change μ.map c = _ at hdil
  have hcomp : μ.map e = (μ.map c).map D := by
    rw [Measure.map_map D.continuous.measurable c.continuous.measurable]
    rfl
  rw [hcomp, hdil, Measure.map_smul _ D.continuous.measurable.aemeasurable, Nat.cast_pow] at hmap
  let q : ℝ≥0∞ := LocalDensityMass.Hanke.DVR.q A
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne'
  have hqtop : q ≠ ⊤ := ENNReal.natCast_ne_top _
  change q ^ (k * Fintype.card ι) • μ.map D = q ^ a • ν at hmap
  have hscalar : q ^ a = q ^ (k * Fintype.card ι) * q ^ N := by
    rw [← zpow_natCast q a, ha, ENNReal.zpow_add hq hqtop, zpow_natCast]
  rw [hscalar, mul_smul] at hmap
  have hm := congrArg ((q ^ (k * Fintype.card ι))⁻¹ • ·) hmap
  simpa only [smul_smul, ENNReal.inv_mul_cancel (pow_ne_zero _ hq)
    (ENNReal.pow_ne_top hqtop), ENNReal.inv_mul_cancel_left (pow_ne_zero _ hq)
    (ENNReal.pow_ne_top hqtop), one_smul] using hm

omit [ProperSpace K] [MeasurableSpace (ι → K)] [BorelSpace (ι → K)] [DecidableEq ι] in
/-- A uniformizer power clears all entries of the same finite field matrix. -/
theorem exists_integral_rescaling (A : Subring K) [IsDiscreteValuationRing A]
    [IsFractionRing A K] (π : A) (hπ : Irreducible π) (B : Matrix ι ι K) :
    ∃ (k : ℕ) (C : Matrix ι ι A), ∀ i j, (C i j : K) = (π : K) ^ k * B i j := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) (fun ij : ι × ι => B ij.1 ij.2)
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property) hπ
  choose a ha using hb
  let C : Matrix ι ι A := fun i j => (↑u⁻¹ : A) * a (i, j)
  refine ⟨k, C, fun i j => ?_⟩
  have hm := ha (i, j)
  rw [Algebra.smul_def, hu, map_mul, map_pow] at hm
  change algebraMap A K ((↑u⁻¹ : A) * a (i, j)) = (π : K) ^ k * B i j
  rw [map_mul, hm, mul_assoc, ← mul_assoc _ (algebraMap A K (↑u : A)),
    ← map_mul, Units.inv_mul, map_one, one_mul]
  rfl

/-- The signed determinant controls Haar transport with both coordinate lattices normalized. -/
theorem coordinateDerivative_haar
    (A : Subring K) [IsDiscreteValuationRing A] [IsFractionRing A K]
    [Finite (IsLocalRing.ResidueField A)] (hA : IsOpen (A : Set K))
    (π : A) (hπ : Irreducible π) (D : (ι → K) ≃L[K] (ι → K))
    (N : ℤ) (hN : LocalDensityMass.DVR.value π hπ (LinearMap.toMatrix' D.toLinearMap).det = N)
    (μ ν : Measure (ι → K)) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hμ : μ (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1)
    (hν : ν (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1) :
    μ.map D = (LocalDensityMass.Hanke.DVR.q A : ℝ≥0∞) ^ N • ν := by
  obtain ⟨k, C, hC⟩ := exists_integral_rescaling A π hπ (LinearMap.toMatrix' D.toLinearMap)
  exact rescaledDerivative_haar A hA π hπ k D C hC N hN μ ν hμ hν

end LocalDensityMass.Manuscript.Section08
