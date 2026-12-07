import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions
import LocalDensityMass.Invariants.CanonicalParity
import LocalDensityMass.Geometry.Components.OddComponents.ComponentRelations

/-! Source rescaling relations on integral and residual carriers.
The resulting finite relation quotient is not yet identified with π₀(U). -/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Source ℓ_i=1, distinct from the signed-determinant edge condition. -/
def RescalingCondition (i : ℕ) : Prop :=
  ∃ b ∈ L.normGroup (L.pairingLattice D.uniformizer (i+1)),
    IsDiscreteValuationRing.addVal A b = ((D.ramificationIndex+i : ℕ) : ℕ∞)

/-- Norm/weight valuation indicator. -/
theorem rescalingCondition_iff_exponents (i : ℕ) :
    L.RescalingCondition D i ↔
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible (i+1) ≤
        D.ramificationIndex+i ∨
      (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (i+1) ≤
        D.ramificationIndex+i ∧
       (D.ramificationIndex+i)%2 =
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (i+1)%2) := by
  unfold RescalingCondition
  rw [L.canonicalNormGroup_valuation_criterion D]
  have h := L.canonicalNormExponent_le_weightExponent
    D.uniformizer D.uniformizer_irreducible (i+1)
  omega

/-- The scale correction is deeper, so ℓ_i supplies a represented norm. -/
theorem rescalingCondition_iff_represented (i : ℕ) :
    L.RescalingCondition D i ↔
      ∃ w : L.pairingLattice D.uniformizer (i+1),
        IsDiscreteValuationRing.addVal A (L.Q w) =
          ((D.ramificationIndex+i : ℕ) : ℕ∞) :=
  L.normGroup_value_iff_represented_of_deep_scale D _ i
    (L.pairingLattice_scaleIdeal_le D.uniformizer (i+1))

/-- Represented vector. No residual, unit or reflection certificate. -/
structure RescalingVector (i : ℕ) where
  vector : L.pairingLattice D.uniformizer (i+1)
  valuation : IsDiscreteValuationRing.addVal A (L.Q vector) =
    ((D.ramificationIndex+i : ℕ) : ℕ∞)

namespace RescalingVector
variable {L D} {i : ℕ} (v : L.RescalingVector D i)

def lowerVector : L.normLattice D.uniformizer i :=
  ⟨v.vector, fun y => dvd_trans (pow_dvd_pow D.uniformizer (by omega)) (v.vector.property y),
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by
      rw [normalizationFactor_valuation D i,v.valuation])⟩

def upperVector : L.normLattice D.uniformizer (i+2) := by
  refine ⟨D.uniformizer • (v.vector : Fin n → A), ?_, ?_⟩
  · intro y
    obtain ⟨c,hc⟩ := v.vector.property y
    refine ⟨c,?_⟩
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hc]
    rw [show i+2 = (i+1)+1 by omega,pow_succ]
    ring
  · obtain ⟨c,hc⟩ := v.lowerVector.property.2
    change L.Q (v.vector : Fin n → A) = 2*D.uniformizer^i*c at hc
    refine ⟨c,?_⟩
    rw [QuadraticMap.map_smul]
    simp only [smul_eq_mul,hc,pow_add,pow_two]
    ring

theorem lower_polar (y : L.normLattice D.uniformizer i) :
    D.uniformizer^(i+1) ∣ L.h v.lowerVector y := v.vector.property y

theorem upper_polar (y : L.normLattice D.uniformizer (i+2)) :
    D.uniformizer^(i+3) ∣ L.h v.upperVector y := by
  obtain ⟨c,hc⟩ := y.property.1 v.vector
  refine ⟨c,?_⟩
  change L.h (D.uniformizer • (v.vector : Fin n → A)) y = _
  rw [map_smul,LinearMap.smul_apply,L.h_symmetric.eq v.vector y,hc]
  simp only [smul_eq_mul]
  rw [show i+3 = (i+2)+1 by omega,pow_succ]
  ring

theorem lower_unit : IsUnit (L.integralQValue D.uniformizer i v.lowerVector) := by
  rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  change D.reduction (L.integralQValue D.uniformizer i v.lowerVector) ≠ 0
  exact (L.residualQuadratic_mk_ne_zero_iff D i v.lowerVector).mpr v.valuation

theorem normalized_value_eq :
    L.integralQValue D.uniformizer (i+2) v.upperVector =
      L.integralQValue D.uniformizer i v.lowerVector :=
  L.integralQValue_rescale D.uniformizer i D.uniformizer_irreducible.ne_zero
    v.lowerVector v.upperVector rfl

theorem upper_unit : IsUnit (L.integralQValue D.uniformizer (i+2) v.upperVector) :=
  v.normalized_value_eq.symm ▸ v.lower_unit

theorem upper_valuation : IsDiscreteValuationRing.addVal A (L.Q v.upperVector) =
    ((D.ramificationIndex+(i+2) : ℕ) : ℕ∞) := by
  rw [← L.integralQValue_spec D.uniformizer (i+2) v.upperVector,
    IsDiscreteValuationRing.addVal_mul,normalizationFactor_valuation D (i+2),
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr v.upper_unit,add_zero]

include v in
theorem odd_endpoints :
    i ∈ L.oddResidualIndices D ∧ i+2 ∈ L.oddResidualIndices D := by
  have hl := (L.residualDimension_odd_iff_witness D i).mpr
    ⟨v.lowerVector,v.valuation,v.lower_polar⟩
  have hu := (L.residualDimension_odd_iff_witness D (i+2)).mpr
    ⟨v.upperVector,v.upper_valuation,v.upper_polar⟩
  rw [L.mem_oddResidualIndices D i,L.mem_oddResidualIndices D (i+2)]
  exact ⟨⟨by rcases hl with ⟨k,hk⟩; omega,hl⟩,
    ⟨by rcases hu with ⟨k,hk⟩; omega,hu⟩⟩

/-- Q integral isometries agree, before any component map. -/
theorem reflection_eq :
    L.integralReflection D.uniformizer (i+2) D.uniformizer_irreducible.ne_zero
      v.upperVector v.upper_unit =
    L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero
      v.lowerVector v.lower_unit :=
  L.integralReflection_rescale D.uniformizer i D.uniformizer_irreducible.ne_zero
    v.lowerVector v.lower_unit v.upperVector rfl v.upper_unit

theorem reflectionElement_eq :
    L.integralReflectionElement D (i+2) v.upperVector v.upper_unit =
      L.integralReflectionElement D i v.lowerVector v.lower_unit := by
  apply Subtype.ext
  exact congrArg (fun e : L.IntegralIsometry L => e.toLinearEquiv) v.reflection_eq

theorem reflection_mem_kernel :
    L.integralReflectionElement D i v.lowerVector v.lower_unit ∈ L.residualActionKernel D :=
  L.integralReflectionElement_mem_kernel D i v.lowerVector v.lower_unit v.lower_polar

end RescalingVector

/-- Public source relation witness is constructed from the norm group. -/
theorem exists_rescalingVector (i : ℕ) (hi : L.RescalingCondition D i) :
    Nonempty (L.RescalingVector D i) := by
  obtain ⟨w,hw⟩ := (L.rescalingCondition_iff_represented D i).mp hi
  exact ⟨⟨w,hw⟩⟩

theorem rescalingCondition_odd_endpoints (i : ℕ) (hi : L.RescalingCondition D i) :
    i ∈ L.oddResidualIndices D ∧ i+2 ∈ L.oddResidualIndices D := by
  obtain ⟨v⟩ := L.exists_rescalingVector D i hi
  exact v.odd_endpoints

/-- Finite source relation indices. Their finiteness is derived from I_odd. -/
def rescalingIndices : Finset ℕ :=
  (L.oddResidualIndices D).filter (L.RescalingCondition D)

@[simp] theorem mem_rescalingIndices (i : ℕ) :
    i ∈ L.rescalingIndices D ↔ L.RescalingCondition D i := by
  simp only [rescalingIndices,Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨(L.rescalingCondition_odd_endpoints D i h).1,h⟩⟩

theorem rescaling_index_bound (i : ℕ) (hi : L.RescalingCondition D i) :
    i+2 ≤ L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex := by
  have hp := ((L.mem_oddResidualIndices D (i+2)).mp
    (L.rescalingCondition_odd_endpoints D i hi).2).1
  by_contra hn
  have hz := L.residualDimension_zero_above_jordanScaleBound D (i+2) (by omega)
  omega

/-- Finite cutoff, written without a clipped subtraction when s_t+e<2. -/
theorem rescalingIndices_eq_filter_range :
    L.rescalingIndices D =
      (Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+
        D.ramificationIndex+1)).filter (fun i =>
          i+2 ≤ L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+
            D.ramificationIndex ∧ L.RescalingCondition D i) := by
  ext i
  simp only [L.mem_rescalingIndices D,Finset.mem_filter,Finset.mem_range]
  constructor
  · intro hi
    have hb := L.rescaling_index_bound D i hi
    exact ⟨by omega,hb,hi⟩
  · exact fun h => h.2.2

theorem rescalingIndices_eq_empty_of_small_bound
    (hb : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+
      D.ramificationIndex < 2) : L.rescalingIndices D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := L.rescaling_index_bound D i ((L.mem_rescalingIndices D i).mp hi)
  omega

/-- The proved endpoint semantics give the stated isomorphism. Component identification is separate. -/
def canonicalComponentRelations : LocalDensityMass.ComponentRelations where
  oddIndices := L.oddResidualIndices D
  edgeStarts := L.rescalingIndices D
  edge_endpoints i hi := L.rescalingCondition_odd_endpoints D i
    ((L.mem_rescalingIndices D i).mp hi)

theorem canonicalRelationQuotient_finrank :
    Module.finrank LocalDensityMass.F₂ (L.canonicalComponentRelations D).ComponentQuotient =
      (L.oddResidualIndices D).card-(L.rescalingIndices D).card :=
  (L.canonicalComponentRelations D).quotient_finrank

theorem canonicalRelationQuotient_card :
    Nat.card (L.canonicalComponentRelations D).ComponentQuotient =
      2^((L.oddResidualIndices D).card-(L.rescalingIndices D).card) :=
  (L.canonicalComponentRelations D).quotient_card

end LocalDensityMass.BasedLattice
