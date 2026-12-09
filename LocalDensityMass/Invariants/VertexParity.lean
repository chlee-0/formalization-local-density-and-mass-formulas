import LocalDensityMass.Foundations.OrthogonalGroups.RadicalInvariants
import LocalDensityMass.Invariants.QuadraticParity
import LocalDensityMass.Foundations.GroupSchemes.BaseRealization

/-! The first vertex condition of prop:beta-odd-quotients on X_i/B_i/V_i.
The determinant edge and the unimodular classification lemma are separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The first condition in eq:beta-vertex-edge-indicators. -/
def VertexCondition (i : ℕ) : Prop :=
  L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤ D.ramificationIndex+i ∨
    (L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i ≤ D.ramificationIndex+i ∧
      (D.ramificationIndex+i)%2 =
        (L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2)

theorem vertexCondition_iff_normGroup_value (i : ℕ) :
    L.VertexCondition D i ↔
      ∃ b ∈ L.normGroup (L.pairingRadicalLattice D.uniformizer i),
        IsDiscreteValuationRing.addVal A b = ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
  rw [L.radicalNormGroup_valuation_criterion D]
  unfold VertexCondition
  have h := L.radicalNormExponent_le_weightExponent D.uniformizer D.uniformizer_irreducible i
  omega

theorem normalizationFactor_valuation (i : ℕ) :
    IsDiscreteValuationRing.addVal A (2*D.uniformizer^i) = ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
  rw [IsDiscreteValuationRing.addVal_mul, D.ramification_eq_valuation,
    D.uniformizer_irreducible.addVal_pow]
  simp only [Nat.cast_add]

/-- A norm-group value whose scale correction lies one layer deeper is an
represented norm at the same valuation. -/
theorem normGroup_value_iff_represented_of_deep_scale
    (S : Submodule A (Fin n → A)) (i : ℕ)
    (hS : L.scaleIdeal S ≤ Ideal.span {D.uniformizer^(i+1)}) :
    (∃ b ∈ L.normGroup S,
      IsDiscreteValuationRing.addVal A b = ((D.ramificationIndex+i : ℕ) : ℕ∞)) ↔
      ∃ x : S, IsDiscreteValuationRing.addVal A (L.Q x) = ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨b,⟨x,c,hc,heq⟩,hb⟩
    have hd : D.uniformizer^(i+1) ∣ c := Ideal.mem_span_singleton.mp
      (hS hc)
    have hcval : ((i+1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal A c := by
      rw [← D.uniformizer_irreducible.addVal_pow (i+1)]
      exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    have hcv : ((D.ramificationIndex+i+1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal A (2*c) := by
      rw [IsDiscreteValuationRing.addVal_mul, D.ramification_eq_valuation]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        add_le_add_left hcval (D.ramificationIndex : ℕ∞)
    have hlt : IsDiscreteValuationRing.addVal A b < IsDiscreteValuationRing.addVal A (2*c) := by
      rw [hb]
      exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self (D.ramificationIndex+i))) hcv
    refine ⟨x,?_⟩
    have hx : L.Q x = b-2*c := by rw [heq]; ring
    rw [hx, (IsDiscreteValuationRing.addVal A).map_sub_eq_of_lt_left hlt, hb]
  · rintro ⟨x,hx⟩
    exact ⟨L.Q x,⟨x,0,by simp,by simp⟩,hx⟩

/-- The 2 scale term lies one layer deeper, so a group value at e+i is an
represented Q value on X_i with that same valuation. -/
theorem vertexCondition_iff_represented_norm (i : ℕ) :
    L.VertexCondition D i ↔
      ∃ x : L.pairingRadicalLattice D.uniformizer i,
        IsDiscreteValuationRing.addVal A (L.Q x) = ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
  rw [L.vertexCondition_iff_normGroup_value D i]
  exact L.normGroup_value_iff_represented_of_deep_scale D _ i
    (L.pairingRadicalLattice_scaleIdeal_le D.uniformizer i)

theorem normLattice_mem_of_norm_valuation (i : ℕ)
    (x : L.pairingRadicalLattice D.uniformizer i)
    (hx : IsDiscreteValuationRing.addVal A (L.Q x) = ((D.ramificationIndex+i : ℕ) : ℕ∞)) :
    (x : Fin n → A) ∈ L.normLattice D.uniformizer i := by
  refine ⟨x.property.1, IsDiscreteValuationRing.addVal_le_iff_dvd.mp ?_⟩
  rw [normalizationFactor_valuation D i, hx]

/-- Exact residual quadratic nonvanishing is measured by valuation e+i. -/
theorem residualQuadratic_mk_ne_zero_iff (i : ℕ) (x : L.normLattice D.uniformizer i) :
    letI := L.residualModule D i;
    L.residualQuadratic D i (Submodule.Quotient.mk x) ≠ 0 ↔
      IsDiscreteValuationRing.addVal A (L.Q x) = ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
  letI := L.residualModule D i
  rw [L.residualQuadratic_mk]
  have hunit : D.reduction (L.integralQValue D.uniformizer i x) ≠ 0 ↔
      IsDiscreteValuationRing.addVal A (L.integralQValue D.uniformizer i x) = 0 := by
    rw [IsDiscreteValuationRing.addVal_eq_zero_iff]
    rw [← IsLocalRing.notMem_maximalIdeal]
    rw [D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    rfl
  rw [hunit, ← L.integralQValue_spec D.uniformizer i x,
    IsDiscreteValuationRing.addVal_mul, normalizationFactor_valuation D i]
  constructor
  · intro h; simp [h]
  · intro h
    by_cases ht : IsDiscreteValuationRing.addVal A (L.integralQValue D.uniformizer i x) = ⊤
    · simp only [ht, add_top] at h
      exact False.elim (ENat.top_ne_coe (D.ramificationIndex+i) h)
    · have hnat := ENat.coe_toNat ht
      rw [← hnat] at h
      have heq : D.ramificationIndex+i+
          (IsDiscreteValuationRing.addVal A (L.integralQValue D.uniformizer i x)).toNat =
          D.ramificationIndex+i := by exact_mod_cast h
      have hz : (IsDiscreteValuationRing.addVal A (L.integralQValue D.uniformizer i x)).toNat = 0 := by omega
      rw [← hnat,hz]; rfl

/-- H divisibility is exactly zero reduced polar pairing. -/
theorem residualQuadratic_polar_mk_eq_zero_iff (i : ℕ)
    (x y : L.normLattice D.uniformizer i) :
    letI := L.residualModule D i;
    QuadraticMap.polar (L.residualQuadratic D i)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0 ↔
        D.uniformizer^(i+1) ∣ L.h x y := by
  letI := L.residualModule D i
  rw [L.residualQuadratic_polar_mk]
  change D.reduction ((L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero).polarBilin x y) = 0 ↔ _
  have heq : L.integralPairingValue D.uniformizer i ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ =
      (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero).polarBilin x y := by
    apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
    rw [L.integralPairingValue_spec, L.integralQuadratic_polar_spec]
  rw [← heq]
  exact L.reducedPairingA_eq_zero D.uniformizer i D.reduction D.reduction_kernel
    D.uniformizer_irreducible.ne_zero ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩

/-- Complete finite-field parity comparison on the residual quotient. -/
theorem residualDimension_odd_iff_witness (i : ℕ) :
    Odd (L.residualDimension D i) ↔
      ∃ x : L.normLattice D.uniformizer i,
        IsDiscreteValuationRing.addVal A (L.Q x) = ((D.ramificationIndex+i : ℕ) : ℕ∞) ∧
          ∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h x y := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  change Odd (Module.finrank κ (L.Residual D i)) ↔ _
  rw [Quadratic.odd_finrank_iff_polar_witness (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i)]
  constructor
  · rintro ⟨z,hz,hpol⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
    exact ⟨x,(L.residualQuadratic_mk_ne_zero_iff D i x).mp hz,
      fun y => (L.residualQuadratic_polar_mk_eq_zero_iff D i x y).mp (hpol (Submodule.Quotient.mk y))⟩
  · rintro ⟨x,hx,hpol⟩
    refine ⟨Submodule.Quotient.mk x,(L.residualQuadratic_mk_ne_zero_iff D i x).mpr hx,?_⟩
    intro z
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
    exact (L.residualQuadratic_polar_mk_eq_zero_iff D i x y).mpr (hpol y)

/-- First branch of prop:beta-odd-quotients. No upper support-bound premise,
classification result or polar-nondegeneracy hypothesis is required. -/
theorem vertexCondition_residualDimension_odd (i : ℕ) (hi : L.VertexCondition D i) :
    Odd (L.residualDimension D i) := by
  obtain ⟨x,hx⟩ := (L.vertexCondition_iff_represented_norm D i).mp hi
  exact (L.residualDimension_odd_iff_witness D i).mpr
    ⟨⟨x,L.normLattice_mem_of_norm_valuation D i x hx⟩,hx,fun y => x.property.2 y y.property.1⟩

/-- The intersection B_i ∩ X_i, retained as a submodule of B_i. -/
def radicalNormIntersection (i : ℕ) : Submodule A (L.normLattice D.uniformizer i) :=
  (L.pairingRadicalLattice D.uniformizer i).comap (L.normLattice D.uniformizer i).subtype

theorem piMultiple_le_radicalNormIntersection (i : ℕ) :
    L.piMultiple D i ≤ L.radicalNormIntersection D i := by
  rintro x ⟨y,rfl⟩
  exact L.pairingRadicalLattice_smul_mem D.uniformizer i ⟨y.val,y.property.1⟩

/-- The negative vertex condition kills both Q and its polar on B_i ∩ X_i. -/
theorem radicalNormIntersection_le_quadraticKernel (i : ℕ)
    (hi : ¬ L.VertexCondition D i) :
    L.radicalNormIntersection D i ≤ L.quadraticKernel D i := by
  letI := Module.compHom κ D.reduction
  intro x hx
  have hval : IsDiscreteValuationRing.addVal A (L.Q x) ≠
      ((D.ramificationIndex+i : ℕ) : ℕ∞) := by
    intro heq
    exact hi ((L.vertexCondition_iff_represented_norm D i).mpr ⟨⟨x.val,hx⟩,heq⟩)
  refine ⟨?_,?_⟩
  · have hz : L.residualQuadratic D i (Submodule.Quotient.mk x) = 0 :=
      not_ne_iff.mp (fun hn => hval ((L.residualQuadratic_mk_ne_zero_iff D i x).mp hn))
    simpa only [L.residualQuadratic_mk, L.reducedIntegralQuadratic_apply] using hz
  · intro y
    have hz := (L.residualQuadratic_polar_mk_eq_zero_iff D i x y).mpr
      (hx.2 y.val y.property.1)
    rw [L.residualQuadratic_polar_mk] at hz
    change D.reduction ((L.integralQuadratic D.uniformizer i
      D.uniformizer_irreducible.ne_zero).polarBilin x y) = 0 at hz
    simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      reducedIntegralQuadratic_apply, integralQuadratic_apply, map_sub] using hz

/-- Quadratic descent to B_i/(B_i ∩ X_i) when the vertex is absent. -/
def noVertexQuadraticA (i : ℕ) (hi : ¬ L.VertexCondition D i) :
    letI := Module.compHom κ D.reduction;
    QuadraticMap A ((L.normLattice D.uniformizer i) ⧸ L.radicalNormIntersection D i) κ := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.quotient (L.reducedIntegralQuadratic D i)
    (L.radicalNormIntersection D i) (L.radicalNormIntersection_le_quadraticKernel D i hi)

theorem residualDimension_zero_of_missing_noVertex (i : ℕ)
    (hmissing : i ∉ L.jordanScales D) (hi : ¬ L.VertexCondition D i) :
    L.residualDimension D i = 0 := by
  apply (L.residualDimension_zero_iff D i).mpr
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro x _
  apply L.radicalNormIntersection_le_quadraticKernel D i hi
  change x.val ∈ L.pairingRadicalLattice D.uniformizer i
  rw [L.pairingRadicalLattice_eq_pairing_of_missing D i hmissing]
  exact x.property.1

theorem residualDimension_odd_iff_vertex_of_missing (i : ℕ)
    (hmissing : i ∉ L.jordanScales D) :
    Odd (L.residualDimension D i) ↔ L.VertexCondition D i := by
  constructor
  · intro hodd
    by_contra hi
    rw [L.residualDimension_zero_of_missing_noVertex D i hmissing hi] at hodd
    exact (by decide : ¬ Odd (0 : ℕ)) hodd
  · exact L.vertexCondition_residualDimension_odd D i

/-- The high norm bound makes the genuine B_i and A_i coincide. -/
theorem normLattice_eq_pairing_of_canonicalNorm_bound (i : ℕ)
    (hi : D.ramificationIndex+i ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    L.normLattice D.uniformizer i = L.pairingLattice D.uniformizer i := by
  apply le_antisymm
  · intro x hx; exact hx.1
  · intro x hx
    refine ⟨hx,IsDiscreteValuationRing.addVal_le_iff_dvd.mp ?_⟩
    rw [normalizationFactor_valuation D i]
    have hmem := L.norm_mem_normIdeal (L.pairingLattice D.uniformizer i) ⟨x,hx⟩
    rw [L.canonicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i] at hmem
    have hv := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      (Ideal.mem_span_singleton.mp hmem)
    rw [D.uniformizer_irreducible.addVal_pow] at hv
    exact le_trans (by exact_mod_cast hi) hv

theorem residualDimension_odd_iff_vertex_of_canonicalNorm_bound (i : ℕ)
    (hi : D.ramificationIndex+i ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    Odd (L.residualDimension D i) ↔ L.VertexCondition D i := by
  constructor
  · intro hodd
    obtain ⟨x,hx,hpol⟩ := (L.residualDimension_odd_iff_witness D i).mp hodd
    apply (L.vertexCondition_iff_represented_norm D i).mpr
    refine ⟨⟨x.val,x.property.1,?_⟩,hx⟩
    intro y hy
    exact hpol ⟨y,by rwa [L.normLattice_eq_pairing_of_canonicalNorm_bound D i hi]⟩
  · exact L.vertexCondition_residualDimension_odd D i

theorem residualDimension_even_of_canonicalNorm_bound_noVertex (i : ℕ)
    (hbound : D.ramificationIndex+i ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (hi : ¬ L.VertexCondition D i) : Even (L.residualDimension D i) := by
  exact Nat.not_odd_iff_even.mp
    (fun hodd => hi ((L.residualDimension_odd_iff_vertex_of_canonicalNorm_bound D i hbound).mp hodd))

end LocalDensityMass.BasedLattice
