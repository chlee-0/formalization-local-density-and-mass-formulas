import LocalDensityMass.LocalDensity.Basic.DVRDeterminantIndex
import LocalDensityMass.LocalDensity.Basic.LinearHaarLatticeIndex

/-! Haar dilation in the coefficient lattice of the upper Gram-error coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ENat

namespace LocalDensity

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι]

private def coordinateInclusion (A : Subring K) : (ι → A) →+ (ι → K) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coordinatewise integral lattice inside the ambient field coordinates. -/
def dvrCoordinateLattice (A : Subring K) : AddSubgroup (ι → K) :=
  (⊤ : AddSubgroup (ι → A)).map (coordinateInclusion A)

private theorem isOpen_dvrCoordinateLattice (A : Subring K) (hA : IsOpen (A : Set K)) :
    IsOpen (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) := by
  have hset : (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) =
      ⋂ i : ι, (fun x : ι → K => x i) ⁻¹' (A : Set K) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact fun i => (v i).property
    · intro hx
      exact ⟨fun i => ⟨x i, hx i⟩, trivial, rfl⟩
  rw [hset]
  exact isOpen_iInter_of_finite fun i => hA.preimage (continuous_apply i)

private def coordinateDilation (c : K) (hc : c ≠ 0) : (ι → K) ≃ₜ+ (ι → K) where
  toAddEquiv :=
    { toFun := fun x i => c * x i
      invFun := fun x i => c⁻¹ * x i
      left_inv := by
        intro x
        funext i
        change c⁻¹ * (c * x i) = x i
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := by
        intro x
        funext i
        change c * (c⁻¹ * x i) = x i
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      map_add' := by
        intro x y
        funext i
        exact mul_add c (x i) (y i) }
  continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)

variable [ProperSpace K]
variable [m : MeasurableSpace (ι → K)] [borel : @BorelSpace (ι → K) _ m]

/-- Multiplication by the uniformizer power on every error coordinate
pushes normalized field Haar forward with the exact DVR index. -/
theorem map_addHaar_uniformizerPow
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (π : A) (hπ : Irreducible π) (j : ℕ)
    (μ : Measure (ι → K)) [hHaar : μ.IsAddHaarMeasure]
    (hμ : μ (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1) :
    Measure.map (fun x i => (π : K) ^ j * x i) μ =
      ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card ι) : ℕ) : ℝ≥0∞) • μ := by
  classical
  have hπK : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let e : (ι → K) ≃ₜ+ (ι → K) := coordinateDilation ((π : K) ^ j) (pow_ne_zero _ hπK)
  let P : AddSubgroup (ι → K) := dvrCoordinateLattice A
  let U := P.map e.toAddEquiv.toAddMonoidHom
  let a : (ι → A) →+ (ι → K) := coordinateInclusion A
  let f : (ι → A) →ₗ[A] (ι → A) := (π ^ j) • LinearMap.id
  have ha : Function.Injective a := by
    intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have hi : π ^ j * x i = π ^ j * y i := congrFun h i
    exact mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) hi
  have hcomm : e.toAddEquiv.toAddMonoidHom.comp a = a.comp f.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change (π : K) ^ j * (x i : K) = ((π ^ j * x i : A) : K)
    rw [Subring.coe_mul, Subring.coe_pow]
  have hrange : (⊤ : AddSubgroup (ι → A)).map f.toAddMonoidHom =
      (LinearMap.range f).toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y, _, h⟩
      exact ⟨y, h⟩
    · rintro ⟨y, h⟩
      exact ⟨y, trivial, h⟩
  have hU : U = (LinearMap.range f).toAddSubgroup.map a := by
    change ((⊤ : AddSubgroup (ι → A)).map a).map e.toAddEquiv.toAddMonoidHom = _
    rw [AddSubgroup.map_map, hcomm, ← AddSubgroup.map_map, hrange]
  have hle : U ≤ P := by
    rw [hU]
    exact AddSubgroup.map_mono le_top
  let basis := Pi.basisFun A ι
  have hmatrix : LinearMap.toMatrix basis basis f = (π ^ j) • (1 : Matrix ι ι A) := by
    change LinearMap.toMatrix basis basis ((π ^ j) • LinearMap.id) = _
    rw [map_smul, LinearMap.toMatrix_id]
  have hindex : U.relIndex P = LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card ι) := by
    change U.relIndex ((⊤ : AddSubgroup (ι → A)).map a) = _
    rw [hU, AddSubgroup.relIndex_map_map_of_injective _ _ ha, AddSubgroup.relIndex_top_right]
    change Nat.card ((ι → A) ⧸ LinearMap.range f) = _
    rw [card_quotient_range_eq_q_pow_det basis basis f hf, hmatrix, Matrix.det_smul, Matrix.det_one,
      mul_one, ← pow_mul, hπ.addVal_pow, ENat.toNat_natCast]
  have hfinite : (U.addSubgroupOf P).FiniteIndex := by
    apply AddSubgroup.isFiniteRelIndex_iff_finiteIndex.mp
    apply AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
    rw [hindex]
    exact pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne'
  have hopen : IsOpen (P : Set (ι → K)) := isOpen_dvrCoordinateLattice A hA
  have hm := @map_addHaar_eq_smul_latticeIndex (ι → K) (ι → K) inferInstance inferInstance
    inferInstance m borel inferInstance inferInstance inferInstance m borel inferInstance inferInstance
    e μ μ hHaar hHaar P P hopen hopen hle hfinite hμ hμ
  change Measure.map (fun x i => (π : K) ^ j * x i) μ = (U.relIndex P : ℝ≥0∞) • μ at hm
  rw [hindex] at hm
  exact hm

/-- Restricting normalized Haar before dilation restricts the scaled measure to
the literal image under multiplication by the uniformizer power. -/
theorem map_restrict_addHaar_uniformizerPow
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (π : A) (hπ : Irreducible π) (j : ℕ)
    (μ : Measure (ι → K)) [hHaar : μ.IsAddHaarMeasure]
    (hμ : μ (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1)
    (S : Set (ι → K)) (hS : MeasurableSet S) :
    let f : (ι → K) → (ι → K) := fun x i => (π : K) ^ j * x i
    Measure.map f (μ.restrict S) =
      ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card ι) : ℕ) : ℝ≥0∞) •
        μ.restrict (f '' S) := by
  dsimp only
  have hπK : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let e : (ι → K) ≃ₜ+ (ι → K) := coordinateDilation ((π : K) ^ j) (pow_ne_zero _ hπK)
  have he : Measurable (e : (ι → K) → (ι → K)) := e.continuous.measurable
  have hset : e '' S = e.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, e.symm_apply_apply] using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have himage : MeasurableSet (e '' S) := by
    rw [hset]
    exact e.symm.continuous.measurable hS
  change Measure.map e (μ.restrict S) =
    ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card ι) : ℕ) : ℝ≥0∞) • μ.restrict (e '' S)
  have hm : Measure.map e μ =
      ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card ι) : ℕ) : ℝ≥0∞) • μ :=
    map_addHaar_uniformizerPow A hA π hπ j μ hμ
  calc
    Measure.map e (μ.restrict S) = (Measure.map e μ).restrict (e '' S) := by
      rw [Measure.restrict_map he himage, e.injective.preimage_image S]
    _ = _ := by rw [hm, Measure.restrict_smul]

end LocalDensity
