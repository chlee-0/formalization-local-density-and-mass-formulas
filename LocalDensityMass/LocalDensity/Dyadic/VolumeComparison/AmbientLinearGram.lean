import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientCoordinateHaar
import LocalDensityMass.Invariants.ScalarHaarModulus
import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramDensityStabilization
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductIndex
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Linear Haar transport in the coordinate bases of the mixed Gram chart.
The scaling factor is the Haar character of the inverse-derivative determinant. -/

noncomputable section

open Set MeasureTheory LocalDensityMass.FiniteExtension LocalDensity
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)
open scoped Matrix.Norms.Elementwise ENNReal NNReal

namespace LocalDensityMass.Manuscript.Section08

universe u

local instance choLinearPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choLinearCharZero : CharZero K := charZero K
local instance choLinearNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choLinearUltra : IsUltrametricDist K := ultrametric K
local instance choLinearProper : ProperSpace K := proper K
local instance choLinearDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choLinearFinite : Finite (IsLocalRing.ResidueField (Integers K)) :=
  (integer_facts K).2.2
local instance choLinearFintype : Fintype (Residue K) := residueFintype K
local instance choLinearCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ}
local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "I" => Fin (orthogonalDimension n)
local notation "U" => BasedLattice.GramUpperIndex n
local notation "W" => I → K
local notation "V" => U → K
local notation "S" => I ⊕ U

private abbrev splitCoordinates : (S → K) ≃L[K] W × V :=
  ContinuousLinearEquiv.sumPiEquivProdPi K I U (fun _ => K)

private abbrev ambientBasis (order : S ≃ Fin n × Fin n) : Module.Basis S K M :=
  (Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm

private theorem ambientBasis_entry (order : S ≃ Fin n × Fin n) (X : M) (i : S) :
    (ambientBasis K order).equivFunL X i = X (order i).1 (order i).2 := by
  classical
  let entry : M →ₗ[K] (S → K) :=
    { toFun := fun Y j => Y (order j).1 (order j).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : (ambientBasis K order).equivFunL.toLinearMap = entry := by
    apply (ambientBasis K order).ext
    intro j
    funext k
    change (ambientBasis K order).repr (ambientBasis K order j) k =
      (ambientBasis K order j) (order k).1 (order k).2
    rw [Module.Basis.repr_self]
    change (Finsupp.single j 1 : S →₀ K) k =
      ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm j) (order k).1 (order k).2
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    obtain ⟨a, b, hab⟩ : ∃ a b, order j = (a, b) := ⟨_, _, rfl⟩
    rw [hab, Matrix.stdBasis_eq_single, Matrix.single_apply, Finsupp.single_apply]
    have he : (a = (order k).1 ∧ b = (order k).2) ↔ j = k := by
      constructor
      · rintro ⟨h₁, h₂⟩
        apply order.injective
        rw [hab]
        exact Prod.ext h₁ h₂
      · rintro rfl
        rw [hab]
        exact ⟨rfl, rfl⟩
    by_cases hj : j = k
    · rw [if_pos hj, if_pos (he.mpr hj)]
    · rw [if_neg hj, if_neg (fun h => hj (he.mp h))]
  exact congrFun (DFunLike.congr_fun h X) i

private theorem ambientBasis_preimage (order : S ≃ Fin n × Fin n) :
    (ambientBasis K order).equivFunL ⁻¹'
      (dvrCoordinateLattice (ι := S) A : Set (S → K)) = (gramTubeTargetLattice n A : Set M) := by
  ext X
  simp only [mem_preimage, SetLike.mem_coe, mem_coordinateLattice, ambientBasis_entry]
  rw [gramTubeTargetLattice, AddSubgroup.mem_map]
  constructor
  · intro h
    let Y : Matrix (Fin n) (Fin n) A := fun i j =>
      ⟨X i j, by simpa only [order.apply_symm_apply] using h (order.symm (i, j))⟩
    exact ⟨Y, trivial, rfl⟩
  · rintro ⟨Y, -, rfl⟩ p
    exact (Y (order p).1 (order p).2).property

private theorem splitCoordinates_preimage :
    (splitCoordinates K (n := n)).symm ⁻¹' (dvrCoordinateLattice (ι := S) A : Set (S → K)) =
      (dvrCoordinateLattice (ι := I) A : Set W) ×ˢ (dvrCoordinateLattice (ι := U) A : Set V) := by
  ext x
  simp only [mem_preimage, SetLike.mem_coe, mem_prod, mem_coordinateLattice]
  exact Sum.forall

private theorem splitCoordinates_single (j : S) :
    splitCoordinates K (Pi.single j 1) =
      Sum.elim (fun i => (Pi.single i 1, 0)) (fun i => (0, Pi.single i 1)) j := by
  classical
  cases j with
  | inl j =>
      apply Prod.ext
      · funext k
        change (Pi.single (Sum.inl j) 1 : S → K) (Sum.inl k) = (Pi.single j 1 : I → K) k
        simp [Pi.single_apply]
      · funext k
        change (Pi.single (Sum.inl j) 1 : S → K) (Sum.inr k) = 0
        simp [Pi.single_apply]
  | inr j =>
      apply Prod.ext
      · funext k
        change (Pi.single (Sum.inr j) 1 : S → K) (Sum.inl k) = 0
        simp [Pi.single_apply]
      · funext k
        change (Pi.single (Sum.inr j) 1 : S → K) (Sum.inr k) = (Pi.single j 1 : U → K) k
        simp [Pi.single_apply]

private theorem matrix_inverseCoordinate_det (order : S ≃ Fin n × Fin n)
    (D : M ≃L[K] W × V) :
    LinearMap.det (((splitCoordinates K).trans D.symm).trans
        (ambientBasis K order).equivFunL).toLinearMap =
      (ambientBasis K order).det
        (fun p => D.symm
          (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p)) := by
  classical
  rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix'_apply, Module.Basis.toMatrix_apply]
  change (ambientBasis K order).repr (D.symm (splitCoordinates K (Pi.single j 1))) i = _
  rw [splitCoordinates_single]

/-- The cover's inverse-derivative coefficient is a unit in the base field. -/
theorem choGram_coefficient_exists (order : S ≃ Fin n × Fin n) (D : M ≃L[K] W × V) :
    ∃ a : Kˣ, (a : K) = ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det
      (fun p => D.symm
        (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p)) := by
  let F := ((splitCoordinates K).trans D.symm).trans (ambientBasis K order).equivFunL
  exact ⟨Units.mk0 _ F.toLinearEquiv.isUnit_det'.ne_zero, matrix_inverseCoordinate_det K order D⟩

private theorem haarChar_of_inverseDet (F : (S → K) ≃L[K] (S → K))
    (a : Kˣ) (ha : (a : K) = LinearMap.det F.symm.toLinearMap) :
    ∃ z : ℤ, LocalDensityMass.DVR.value (base K).uniformizer
        (base K).uniformizer_irreducible (LinearMap.toMatrix' F.toLinearMap).det = z ∧
      (distribHaarChar K a : ℝ≥0∞) =
        (LocalDensityMass.Hanke.DVR.q A : ℝ≥0∞) ^ z := by
  let v := LocalDensityMass.DVR.value (F := K) (base K).uniformizer (base K).uniformizer_irreducible
  let d := LinearMap.det F.toLinearMap
  have hd : d ≠ 0 := F.toLinearEquiv.isUnit_det'.ne_zero
  have ht : v d ≠ ⊤ := fun h => hd ((LocalDensityMass.DVR.value_eq_top_iff _ _ _).mp h)
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ht
  refine ⟨z, ?_, ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact hz.symm
  · have hva : v (a : K) = (↑(-z) : WithTop ℤ) := by
      have hdet : (a : K) = d⁻¹ := ha.trans (LinearEquiv.det_coe_symm F.toLinearEquiv)
      have hm : d * (a : K) = 1 := by rw [hdet, mul_inv_cancel₀ hd]
      have h := LocalDensityMass.DVR.value_mul (base K).uniformizer
        (base K).uniformizer_irreducible d (a : K)
      change v (d * (a : K)) = v d + v (a : K) at h
      have hfin : v (a : K) ≠ ⊤ := fun htop =>
        a.ne_zero ((LocalDensityMass.DVR.value_eq_top_iff _ _ _).mp htop)
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hfin
      have h1 : v 1 = 0 := LocalDensityMass.DVR.value_one _ _
      rw [hm, h1, ← hz, ← hw, ← WithTop.coe_add] at h
      have hwz : 0 = z + w := WithTop.coe_inj.mp h
      rw [← hw, show w = -z by omega]
    have hc := NormedDyadicField.distribHaarChar_eq_residue_zpow (base K) a (-z) hva
    have hq : (Nat.card (Residue K) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := Residue K)).ne'
    rw [hc, neg_neg, ENNReal.coe_zpow hq z, ENNReal.coe_natCast, LocalDensityMass.Hanke.DVR.q]

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)] [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)] [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]

/-- The exact coefficient used by the relative chart cover is the determinant
of the inverse derivative. With all three coordinate lattices of mass one,
its scalar Haar character is the forward pushforward factor. -/
theorem choGram_linear_law
    (order : S ≃ Fin n × Fin n) (D : M ≃L[K] W × V) (a : Kˣ)
    (ha : (a : K) = ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det
      (fun p => D.symm
        (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p)))
    (μM : Measure M) (μW : Measure W) (μV : Measure V)
    [μM.IsAddHaarMeasure] [μW.IsAddHaarMeasure] [μV.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (hW : μW (dvrCoordinateLattice (ι := I) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := U) A : Set V) = 1) :
    Measure.map D μM = (distribHaarChar K a : ℝ≥0∞) • (μW.prod μV) := by
  classical
  borelize (S → K)
  let B := (ambientBasis K order).equivFunL
  let P := splitCoordinates K (n := n)
  let F := (B.symm.trans D).trans P.symm
  have hdet : (a : K) = LinearMap.det F.symm.toLinearMap :=
    ha.trans (matrix_inverseCoordinate_det K order D).symm
  obtain ⟨z, hz, hchar⟩ := haarChar_of_inverseDet K F a hdet
  let μ := μM.map B
  let ν := (μW.prod μV).map P.symm
  letI choNormalProper : ProperSpace V := inferInstance
  letI choNormalSigmaCompact : SigmaCompactSpace V :=
    ⟨⟨fun j : ℕ => Metric.closedBall (0 : V) j, fun j => isCompact_closedBall _ _,
      Metric.iUnion_closedBall_nat _⟩⟩
  letI choNormalSigmaFinite : SigmaFinite μV := Measure.IsAddHaarMeasure.sigmaFinite μV
  letI choNormalSFinite : SFinite μV := inferInstance
  letI choTangentMeasurableAdd : MeasurableAdd W := ContinuousAdd.measurableAdd
  letI choNormalMeasurableAdd : MeasurableAdd V := ContinuousAdd.measurableAdd
  letI choProductHaar : (μW.prod μV).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μW μV
  letI choSourceHaar : μ.IsAddHaarMeasure := B.isAddHaarMeasure_map μM
  letI choTargetHaar : ν.IsAddHaarMeasure := P.symm.isAddHaarMeasure_map (μW.prod μV)
  have hA : IsOpen (A : Set K) := by
    have hball : (A : Set K) = Metric.closedBall 0 1 := by
      ext x
      change x ∈ A ↔ dist x 0 ≤ 1
      rw [NormedDyadicField.integer_mem_iff K x, dist_zero_right]
    rw [hball]
    exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
  have hP := (isOpen_coordinateLattice (ι := S) A hA).measurableSet
  have hμ : μ (dvrCoordinateLattice (ι := S) A : Set (S → K)) = 1 := by
    change Measure.map B μM (dvrCoordinateLattice (ι := S) A : Set (S → K)) = 1
    rw [Measure.map_apply B.continuous.measurable hP, ambientBasis_preimage K order]
    exact hM
  have hν : ν (dvrCoordinateLattice (ι := S) A : Set (S → K)) = 1 := by
    change Measure.map P.symm (μW.prod μV) (dvrCoordinateLattice (ι := S) A : Set (S → K)) = 1
    rw [Measure.map_apply P.symm.continuous.measurable hP, splitCoordinates_preimage K,
      Measure.prod_prod, hW, hV, mul_one]
  have hh := coordinateDerivative_haar A hA (base K).uniformizer
    (base K).uniformizer_irreducible F z hz μ ν hμ hν
  have h := congrArg (Measure.map P) hh
  change Measure.map P (Measure.map F μ) =
    Measure.map P ((LocalDensityMass.Hanke.DVR.q A : ℝ≥0∞) ^ z • ν) at h
  have hPB : P ∘ (F ∘ B) = D := funext fun x => by
    change P (P.symm (D (B.symm (B x)))) = D x
    rw [B.symm_apply_apply, P.apply_symm_apply]
  have hPP : P ∘ P.symm = id := funext P.apply_symm_apply
  rw [show μ = Measure.map B μM from rfl, show ν = Measure.map P.symm (μW.prod μV) from rfl,
    Measure.map_map F.continuous.measurable B.continuous.measurable,
    Measure.map_map P.continuous.measurable (F.continuous.measurable.comp B.continuous.measurable),
    hPB, Measure.map_smul _ P.continuous.measurable.aemeasurable,
    Measure.map_map P.continuous.measurable P.symm.continuous.measurable,
    hPP, Measure.map_id, ← hchar] at h
  exact h

end LocalDensityMass.Manuscript.Section08
