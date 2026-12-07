import LocalDensityMass.LocalDensity.Odd.GramTransverseIsometryFactor

/-! The invariant sets `T ∩ gramError⁻¹ C` of the integral Gram tube.

For a Gram matrix `G` over `A` and a set `C` of upper Gram errors, `tubeErrorSet A G π j C`
is the set of matrices in the integral Gram tube whose literal upper Gram error
`(Xᵀ G X − G)_{ab}` (`a ≤ b`, computed over `K`) lies in `C`. Left multiplication by an
integral isometry preserves the tube and the Gram error, so the set is invariant under the
isometry group. It is measurable for measurable `C` and has finite normalized Haar mass.
For the diagonal Gram of the checked product decomposition this discharges every
hypothesis of `isometryFactor_fibre_eq_smul_haar`: each fibre measure
`map isometryFactor (ν.restrict (T ∩ gramError⁻¹ C))` is `c(C) • μH`. -/

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal Classical Pointwise

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "V" => Upper n → K

/-- The literal upper Gram error over `K`. -/
def upperGramError (G : M) (X : M) : V :=
  fun t => (X.transpose * G * X - G) t.val.1 t.val.2

theorem continuous_upperGramError (G : M) : Continuous (upperGramError G : M → V) :=
  continuous_pi fun t => (continuous_apply t.val.2).comp ((continuous_apply t.val.1).comp
    (((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const))

section Invariance

variable (A : Subring K)

/-- The image over `K` of the diagonal Gram over `A`. -/
theorem mapMatrix_diagonalGram (π : A) (s : Fin n → ℕ) (u : Fin n → Aˣ) :
    A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) =
      Matrix.diagonal (fun t => (π : K) ^ s t * ((u t : A) : K)) := by
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  congr 1

/-- An integral isometry leaves the literal Gram error unchanged. -/
theorem upperGramError_isometry_mul (G V' : Matrix (Fin n) (Fin n) A)
    (hV : V'.transpose * G * V' = G) (X : M) :
    upperGramError (A.subtype.mapMatrix G) (A.subtype.mapMatrix V' * X) =
      upperGramError (A.subtype.mapMatrix G) X := by
  have htr : (A.subtype.mapMatrix V').transpose = A.subtype.mapMatrix V'.transpose :=
    Matrix.ext fun _ _ => rfl
  have h : (A.subtype.mapMatrix V').transpose * A.subtype.mapMatrix G *
      A.subtype.mapMatrix V' = A.subtype.mapMatrix G := by
    rw [htr, ← map_mul, ← map_mul, hV]
  funext t
  change ((A.subtype.mapMatrix V' * X).transpose * A.subtype.mapMatrix G *
      (A.subtype.mapMatrix V' * X) - A.subtype.mapMatrix G) t.val.1 t.val.2 =
    (X.transpose * A.subtype.mapMatrix G * X - A.subtype.mapMatrix G) t.val.1 t.val.2
  have hmul : (A.subtype.mapMatrix V' * X).transpose * A.subtype.mapMatrix G *
      (A.subtype.mapMatrix V' * X) = X.transpose * ((A.subtype.mapMatrix V').transpose *
        A.subtype.mapMatrix G * A.subtype.mapMatrix V') * X := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, h]

/-- Left multiplication by an integral isometry preserves the integral Gram tube. -/
theorem isometry_mul_mem_integralTubeSet (G V' : Matrix (Fin n) (Fin n) A) (π : A) (j : ℕ)
    (hV : V'.transpose * G * V' = G) {X : M} (hX : X ∈ integralTubeSet A G π j) :
    A.subtype.mapMatrix V' * X ∈ integralTubeSet A G π j := by
  have heq : A.subtype.mapMatrix V' * X = A.subtype.mapMatrix (V' * integralPart A X) := by
    rw [map_mul, mapMatrix_integralPart A hX.1]
  have hpart : integralPart A (A.subtype.mapMatrix V' * X) = V' * integralPart A X := by
    rw [heq, integralPart_mapMatrix]
  refine ⟨?_, ?_⟩
  · intro a b
    rw [heq]
    exact ((V' * integralPart A X) a b).property
  · intro p
    rw [hpart]
    have hgram : (V' * integralPart A X).transpose * G * (V' * integralPart A X) =
        (integralPart A X).transpose * G * integralPart A X := by
      calc (V' * integralPart A X).transpose * G * (V' * integralPart A X)
          = (integralPart A X).transpose * (V'.transpose * G * V') * integralPart A X := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hV]
    rw [hgram]
    exact hX.2 p

/-- Matrices of the integral Gram tube whose literal upper Gram error lies in `C`. -/
def tubeErrorSet (G : Matrix (Fin n) (Fin n) A) (π : A) (j : ℕ) (C : Set V) : Set M :=
  integralTubeSet A G π j ∩ upperGramError (A.subtype.mapMatrix G) ⁻¹' C

theorem isometry_mul_mem_tubeErrorSet (G V' : Matrix (Fin n) (Fin n) A) (π : A) (j : ℕ)
    (C : Set V) (hV : V'.transpose * G * V' = G) {X : M} (hX : X ∈ tubeErrorSet A G π j C) :
    A.subtype.mapMatrix V' * X ∈ tubeErrorSet A G π j C := by
  refine ⟨isometry_mul_mem_integralTubeSet A G V' π j hV hX.1, ?_⟩
  change upperGramError (A.subtype.mapMatrix G) (A.subtype.mapMatrix V' * X) ∈ C
  rw [upperGramError_isometry_mul A G V' hV]
  exact hX.2

/-- **Invariance.** The sets `T ∩ gramError⁻¹ C` are invariant under the isometry group. -/
theorem matrixIsometryGroup_mul_mem_tubeErrorSet_iff (G : Matrix (Fin n) (Fin n) A) (π : A)
    (j : ℕ) (C : Set V) (v : matrixIsometryGroup G) (X : M) :
    A.subtype.mapMatrix ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * X ∈
        tubeErrorSet A G π j C ↔ X ∈ tubeErrorSet A G π j C := by
  set Vv : Matrix (Fin n) (Fin n) A :=
    ((v : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) with hVvdef
  set Wv : Matrix (Fin n) (Fin n) A :=
    (((v⁻¹ : matrixIsometryGroup G) : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
    with hWvdef
  have hVv : Vv.transpose * G * Vv = G := v.property
  have hWv : Wv.transpose * G * Wv = G := (v⁻¹).property
  have hWV : Wv * Vv = 1 := by
    rw [hWvdef, hVvdef, Subgroup.coe_inv, Units.inv_mul]
  constructor
  · intro h
    have hW := isometry_mul_mem_tubeErrorSet A G Wv π j C hWv h
    rwa [← Matrix.mul_assoc, ← map_mul, hWV, map_one, Matrix.one_mul] at hW
  · exact isometry_mul_mem_tubeErrorSet A G Vv π j C hVv

/-- The tube lies in the integral matrix lattice. -/
theorem integralTubeSet_subset_targetLattice (G : Matrix (Fin n) (Fin n) A) (π : A) (j : ℕ) :
    integralTubeSet A G π j ⊆ (gramTubeTargetLattice n A : Set M) := by
  intro X hX
  show X ∈ gramTubeTargetLattice n A
  exact ⟨(fun a b => ⟨X a b, hX.1 a b⟩ : Matrix (Fin n) (Fin n) A), trivial, rfl⟩

/-- The congruence ideal `(π^j)` is open in `A` when `A` is open in `K`. -/
theorem isOpen_setOf_pow_dvd (hA : IsOpen (A : Set K)) {π : A} (hπ : π ≠ 0) (j : ℕ) :
    IsOpen {a : A | π ^ j ∣ a} := by
  have hc : ((π ^ j : A) : K) ≠ 0 := by
    intro h
    exact pow_ne_zero j hπ (Subtype.ext h)
  have hset : {a : A | π ^ j ∣ a} = Subtype.val ⁻¹' (((π ^ j : A) : K) • (A : Set K)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul,
      SetLike.mem_coe]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(b : K), b.property, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hxy.symm⟩
  rw [hset]
  exact (hA.smul₀ hc).preimage continuous_subtype_val

end Invariance

section Measurable

variable (A : Subring K) [IsDiscreteValuationRing A] [CompactSpace A]

/-- `T ∩ gramError⁻¹ C` is measurable for measurable `C`. -/
theorem measurableSet_tubeErrorSet [mM : MeasurableSpace M] [bM : BorelSpace M]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (π : A) (j : ℕ) (hA : IsOpen (A : Set K)) (hπ : π ≠ 0) (G : Matrix (Fin n) (Fin n) A)
    {C : Set V} (hC : MeasurableSet C) : MeasurableSet (tubeErrorSet A G π j C) := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  exact (isClosed_integralTubeSet A π j (isOpen_setOf_pow_dvd A hA hπ j) G).measurableSet.inter
    ((continuous_upperGramError _).measurable hC)

end Measurable

section Fibre

variable [ProperSpace K] (A : Subring K) [IsDiscreteValuationRing A] [CompactSpace A]
  (I : Ideal A) [IsAdicComplete I A] (π : A) (hπI : π ∈ I) (hπ : π ≠ 0)
  (hπm : π ∈ IsLocalRing.maximalIdeal A) (s : Fin n → ℕ) (u : Fin n → Aˣ) (j : ℕ)
  (hTwo : IsUnit (2 : A)) (hs : ∀ t, s t < j)

/-- **Fibre measures of the Gram-error sets.** For every measurable set `C` of upper Gram
errors, the pushforward under the isometry factor of normalized matrix Haar restricted to
`T ∩ gramError⁻¹ C` is left invariant and is a constant multiple of Haar measure. -/
theorem tubeErrorSet_fibre_eq_smul_haar [mM : MeasurableSpace M] [bM : BorelSpace M]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    [MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    [BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    (μH : Measure (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
    [μH.IsHaarMeasure]
    (ν : Measure M) [ν.IsAddHaarMeasure] (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (C : Set V) (hC : MeasurableSet C) :
    (Measure.map (isometryFactor A I π hπI hπ hπm s u j hTwo hs)
        (ν.restrict (tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j C))).IsMulLeftInvariant ∧
      ∃ c : NNReal, Measure.map (isometryFactor A I π hπI hπ hπm s u j hTwo hs)
        (ν.restrict (tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j C)) =
        c • μH := by
  let G := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  have hsub : tubeErrorSet A G π j C ⊆ (gramTubeTargetLattice n A : Set M) :=
    fun X hX => integralTubeSet_subset_targetLattice A G π j hX.1
  have hfin : ν (tubeErrorSet A G π j C) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hν]; exact ENNReal.one_ne_top) (measure_mono hsub)
  exact isometryFactor_fibre_eq_smul_haar A I π hπI hπ hπm s u j hTwo hs hA hball
    (isOpen_setOf_pow_dvd A hA hπ j) μH ν hν (tubeErrorSet A G π j C)
    (measurableSet_tubeErrorSet A π j hA hπ G hC) (fun X hX => hX.1)
    (matrixIsometryGroup_mul_mem_tubeErrorSet_iff A G π j C) hfin

end Fibre

end LocalDensity.Odd.GramTransverseCoordinates
