import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagIncidence

/-! # Chosen top exterior generators and basis prefixes -/

noncomputable section

open Module

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagGeneratorTransport

open TauCeti TauCeti.Comodule BorelQuotientProperSupplier ExteriorFlagIncidence

universe u

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M] {d : ℕ}

private def prefixIndex (j : Fin (d + 1)) (i : Fin j.val) : Fin d :=
  i.castLT (i.isLt.trans_le (Nat.le_of_lt_succ j.isLt))

private theorem prefixIndex_injective (j : Fin (d + 1)) : Function.Injective (prefixIndex j) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)

private theorem span_basisPrefix (b : Basis (Fin d) k M) (j : Fin (d + 1)) :
    Submodule.span k (Set.range (b ∘ prefixIndex j)) = b.flag j := by
  unfold Basis.flag
  congr 1
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨prefixIndex j i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hi⟩, rfl⟩

/-- The dimension of a basis prefix is its length, including the empty prefix. -/
theorem finrank_basisFlag (b : Basis (Fin d) k M) (j : Fin (d + 1)) :
    Module.finrank k (b.flag j) = j.val := by
  have h := b.linearIndependent.comp (prefixIndex j) (prefixIndex_injective j)
  rw [← span_basisPrefix b j, Module.finrank_eq_card_basis (Basis.span h), Fintype.card_fin]

/-- The same basis prefix indexed by the exterior degree of its subspace. -/
def basisFlagPrefix (b : Basis (Fin d) k M) (j : Fin (d + 1))
    (i : Fin (Module.finrank k (b.flag j))) : M :=
  b (prefixIndex j (i.cast (finrank_basisFlag b j)))

theorem span_basisFlagPrefix (b : Basis (Fin d) k M) (j : Fin (d + 1)) :
    Submodule.span k (Set.range (basisFlagPrefix b j)) = b.flag j := by
  have hrange : Set.range (basisFlagPrefix b j) = Set.range (b ∘ prefixIndex j) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast (finrank_basisFlag b j), rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast (finrank_basisFlag b j).symm, rfl⟩
  exact (congrArg (Submodule.span k) hrange).trans (span_basisPrefix b j)

theorem linearIndependent_basisFlagPrefix (b : Basis (Fin d) k M) (j : Fin (d + 1)) :
    LinearIndependent k (basisFlagPrefix b j) :=
  (b.linearIndependent.comp (prefixIndex j) (prefixIndex_injective j)).comp
    (Fin.cast (finrank_basisFlag b j)) (fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin j.val → ℕ) h))

private theorem span_translated_basisFlagPrefix (b : Basis (Fin d) k M)
    (e : M ≃ₗ[k] M) (j : Fin (d + 1)) :
    Submodule.span k (Set.range (e ∘ basisFlagPrefix b j)) = (b.map e).flag j := by
  calc
    _ = (Submodule.span k (Set.range (basisFlagPrefix b j))).map e.toLinearMap := by
      rw [Submodule.map_span, Set.range_comp]
      rfl
    _ = (b.flag j).map e.toLinearMap := congrArg (Submodule.map e.toLinearMap) (span_basisFlagPrefix b j)
    _ = (b.map e).flag j := (Basis.flag_map b e j).symm

private theorem representsSpan_smul_wedge {n : ℕ} (v : Fin n → M) {c : k} (hc : c ≠ 0) :
    RepresentsSpan n (c • exteriorPower.ιMulti k n v) (Submodule.span k (Set.range v)) := by
  cases n with
  | zero => exact span_range_fin_zero v
  | succ n =>
      let v' := Function.update v 0 (c • v 0)
      refine ⟨v', ?_, le_antisymm ?_ ?_⟩
      · simpa only [v', Function.update_eq_self] using
          (exteriorPower.ιMulti k (n + 1)).map_update_smul v 0 c (v 0)
      · apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change v' j ∈ Submodule.span k (Set.range v)
        by_cases hj : j = 0
        · subst j
          simpa only [v', Function.update_self] using
            (Submodule.span k (Set.range v)).smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
        · have h : v j ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨j, rfl⟩
          simpa only [v', Function.update_of_ne hj] using h
      · apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change v j ∈ Submodule.span k (Set.range v')
        by_cases hj : j = 0
        · subst j
          have h := (Submodule.span k (Set.range v')).smul_mem c⁻¹ (Submodule.subset_span ⟨0, rfl⟩)
          simpa only [v', Function.update_self, smul_smul, inv_mul_cancel₀ hc, one_smul] using h
        · have h : v' j ∈ Submodule.span k (Set.range v') := Submodule.subset_span ⟨j, rfl⟩
          simpa only [v', Function.update_of_ne hj] using h

variable (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Comodule k G M] [Module.Finite k M]

/-- The chosen generator is a nonzero scalar multiple of the basis-prefix wedge. -/
theorem basisFlagGenerator_eq_smul_wedge (b : Basis (Fin d) k M) (j : Fin (d + 1)) :
    ∃ c : k, c ≠ 0 ∧
      (topExteriorFactor G (b.flag j)).generator =
        c • exteriorPower.ιMulti k (Module.finrank k (b.flag j)) (basisFlagPrefix b j) := by
  let W := b.flag j
  let n := Module.finrank k W
  let v := basisFlagPrefix b j
  let vW : Fin n → W := fun i ↦ by
    have hv : v i ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    have hmem := congrArg (fun S : Submodule k M ↦ v i ∈ S) (span_basisFlagPrefix b j)
    exact ⟨v i, hmem.mp hv⟩
  let y := exteriorPower.ιMulti k n v
  have hy : y ∈ LinearMap.range (exteriorPower.map n W.subtype) := by
    refine ⟨exteriorPower.ιMulti k n vW, ?_⟩
    rw [exteriorPower.map_apply_ιMulti] <;> rfl
  have hy0 : y ≠ 0 :=
    (ιMulti_ne_zero_iff_linearIndependent v).mpr (linearIndependent_basisFlagPrefix b j)
  let x : ⋀[k]^n M := (topExteriorFactor G W).generator
  have hline : LinearMap.range (exteriorPower.map n W.subtype) = k ∙ x :=
    topExteriorFactor_generator_range G W
  have hyline : y ∈ k ∙ x := hline ▸ hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyline
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy0 (ha.symm.trans (zero_smul k x))
  refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
  change x = a⁻¹ • y
  calc
    x = (a⁻¹ * a) • x := by rw [inv_mul_cancel₀ ha0, one_smul]
    _ = a⁻¹ • y := by rw [mul_smul, ha]

/-- Under an exterior map, the chosen generator represents the corresponding
stage of the transported basis flag. -/
theorem representsSpan_map_basisFlagGenerator (b : Basis (Fin d) k M)
    (e : M ≃ₗ[k] M) (j : Fin (d + 1)) :
    RepresentsSpan (Module.finrank k (b.flag j))
      (exteriorPower.map (Module.finrank k (b.flag j)) e.toLinearMap
        (topExteriorFactor G (b.flag j)).generator) ((b.map e).flag j) := by
  obtain ⟨c, hc, hgen⟩ := basisFlagGenerator_eq_smul_wedge G b j
  let n := Module.finrank k (b.flag j)
  let x : ⋀[k]^n M := (topExteriorFactor G (b.flag j)).generator
  let F := exteriorPower.map n e.toLinearMap
  change RepresentsSpan n (F x) ((b.map e).flag j)
  have hx : x = c • exteriorPower.ιMulti k n (basisFlagPrefix b j) := hgen
  have hmap : F x = c • exteriorPower.ιMulti k n (e ∘ basisFlagPrefix b j) := by
    rw [hx]
    simp only [F, map_smul, exteriorPower.map_apply_ιMulti, LinearEquiv.coe_coe]
  rw [hmap, ← span_translated_basisFlagPrefix b e j]
  exact representsSpan_smul_wedge (e ∘ basisFlagPrefix b j) hc

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagGeneratorTransport
