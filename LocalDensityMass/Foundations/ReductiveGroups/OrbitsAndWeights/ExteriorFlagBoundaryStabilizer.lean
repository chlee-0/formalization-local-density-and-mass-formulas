import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExteriorFlagOrbitBoundary
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacySupport

/-! # Recover the complete flag from an incident boundary line -/

noncomputable section

open AlgebraicGeometry Module TopologicalSpace WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagBoundaryStabilizer

open TauCeti TauCeti.Comodule
open BorelQuotientProperSupplier ExteriorFlagEquations ExteriorFlagIncidence
  ExteriorFlagRationalAction ExteriorFlagOrbitBoundary ExteriorFlagGeneratorTransport
open ExteriorFlagFactorLocus (sliceRight sliceRight_tmul)
open TensorProductEquations (Vanishes)

universe u

section Tensor

variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]

private theorem exists_dual_one {V : Type*} [AddCommGroup V] [Module k V]
    (x : V) (hx : x ≠ 0) : ∃ φ : Dual k V, φ x = 1 := by
  have h : ∃ φ : Dual k V, φ x ≠ 0 := by
    by_contra! h
    apply hx
    apply (Basis.ofVectorSpace k V).eval_injective
    ext φ
    simpa only [Dual.eval_apply, map_zero, LinearMap.zero_apply] using h φ
  obtain ⟨φ, hφ⟩ := h
  exact ⟨(φ x)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩

private theorem factor_lines_le_of_tmul_line_le {x x' : A} {y y' : B}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : k ∙ (x ⊗ₜ[k] y) ≤ k ∙ (x' ⊗ₜ[k] y')) : k ∙ x ≤ k ∙ x' ∧ k ∙ y ≤ k ∙ y' := by
  obtain ⟨φ, hφ⟩ := exists_dual_one (k := k) x hx
  obtain ⟨ψ, hψ⟩ := exists_dual_one (k := k) y hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.span_singleton_le_iff_mem _ _).mp h)
  constructor
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    refine Submodule.mem_span_singleton.mpr ⟨c * ψ y', ?_⟩
    simpa only [map_smul, sliceRight_tmul, hψ, one_smul, mul_smul] using
      congrArg (sliceRight ψ) hc
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    let e := (TensorProduct.lid k B).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
    refine Submodule.mem_span_singleton.mpr ⟨c * φ x', ?_⟩
    simpa only [e, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφ, one_smul, mul_smul] using congrArg e hc

private theorem factor_lines_eq_of_tmul_line_eq {x x' : A} {y y' : B}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0)
    (h : k ∙ (x ⊗ₜ[k] y) = k ∙ (x' ⊗ₜ[k] y')) : k ∙ x = k ∙ x' ∧ k ∙ y = k ∙ y' := by
  obtain ⟨h₁, h₂⟩ := factor_lines_le_of_tmul_line_le hx hy h.le
  obtain ⟨h₃, h₄⟩ := factor_lines_le_of_tmul_line_le hx' hy' h.ge
  exact ⟨le_antisymm h₁ h₃, le_antisymm h₂ h₄⟩
end Tensor

section Exterior

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]

/-- A nonzero exterior factor determines its represented span by wedge annihilation. -/
theorem mem_representsSpan_iff_wedge_zero {r : ℕ} {x : ⋀[k]^r M} {S : Submodule k M}
    (hx : x ≠ 0) (hS : RepresentsSpan r x S) (w : M) :
    w ∈ S ↔ ExteriorAlgebra.ι k w * (x : ExteriorAlgebra k M) = 0 := by
  cases r with
  | zero =>
      change S = ⊥ at hS
      subst S
      let c := _root_.exteriorPower.zeroEquiv k M x
      have hc : c ≠ 0 := by
        intro h
        apply hx
        apply (_root_.exteriorPower.zeroEquiv k M).injective
        simpa only [map_zero] using h
      let v : Fin 0 → M := fun i ↦ i.elim0
      have heq : x = c • _root_.exteriorPower.ιMulti k 0 v := by
        apply (_root_.exteriorPower.zeroEquiv k M).injective
        simp only [map_smul, _root_.exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one, c]
      rw [heq]
      simp only [Submodule.mem_bot, Submodule.coe_smul, _root_.exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, mul_one,
        smul_eq_zero, hc, false_or, ExteriorAlgebra.ι_eq_zero_iff]
  | succ r =>
      obtain ⟨v, rfl, rfl⟩ := hS
      exact (ι_mul_ιMulti_eq_zero_iff_mem_span v hx w).symm

/-- Proportional nonzero exterior representatives determine the same subspace. -/
theorem representedSpan_eq_of_factor_line_eq {r : ℕ} {x y : ⋀[k]^r M} {S T : Submodule k M}
    (hx : x ≠ 0) (hy : y ≠ 0) (hS : RepresentsSpan r x S) (hT : RepresentsSpan r y T)
    (h : k ∙ x = k ∙ y) : S = T := by
  have hxy : x ∈ k ∙ y := h ▸ Submodule.mem_span_singleton_self x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxy
  have hc₀ : c ≠ 0 := by
    intro hzero
    exact hx (by simpa only [hzero, zero_smul] using hc.symm)
  ext w
  rw [mem_representsSpan_iff_wedge_zero hx hS, mem_representsSpan_iff_wedge_zero hy hT, ← hc]
  simp only [Submodule.coe_smul, mul_smul_comm, smul_eq_zero, hc₀, false_or]

end Exterior

variable {k M : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- Equality of lines of nonzero flag tensors recovers every factor line on the carrier. -/
theorem factor_lines_eq_of_flagTensor_line_eq {d : ℕ} (W : Fin d → Submodule k M)
    (v w : (i : Fin d) → (topExteriorFactor G (W i)).carrier) (a c : k)
    (hv : flagTensor G W v a ≠ 0) (hw : flagTensor G W w c ≠ 0)
    (h : k ∙ flagTensor G W v a = k ∙ flagTensor G W w c) : ∀ i, k ∙ v i = k ∙ w i := by
  induction d with
  | zero => exact fun i ↦ i.elim0
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let v' : (i : Fin d) → (topExteriorFactor G (W' i)).carrier := fun i ↦ v i.succ
      let w' : (i : Fin d) → (topExteriorFactor G (W' i)).carrier := fun i ↦ w i.succ
      let t := flagTensor G W' v' a
      let s := flagTensor G W' w' c
      have hv' : v 0 ⊗ₜ[k] t ≠ 0 := hv
      have hw' : w 0 ⊗ₜ[k] s ≠ 0 := hw
      have ht : t ≠ 0 := fun hz ↦ hv' (by rw [hz, TensorProduct.tmul_zero])
      have hs : s ≠ 0 := fun hz ↦ hw' (by rw [hz, TensorProduct.tmul_zero])
      change k ∙ (v 0 ⊗ₜ[k] t) = k ∙ (w 0 ⊗ₜ[k] s) at h
      obtain ⟨hhead, htail⟩ := factor_lines_eq_of_tmul_line_eq
        ((flagTensor_nonzero_factors G W v a hv).2 0) ht
        ((flagTensor_nonzero_factors G W w c hw).2 0) hs h
      exact Fin.cases hhead (ih W' v' w' ht hs htail)

/-- The point action on a recursive flag tensor acts on its factors. -/
theorem basePointsRepresentation_flagTensor {d : ℕ} (W : Fin d → Submodule k M)
    (g : WithConv (G →ₐ[k] k)) (v : (i : Fin d) → (topExteriorFactor G (W i)).carrier) (a : k) :
    basePointsRepresentation (exteriorFlagLine G W).carrier g (flagTensor G W v a) =
      flagTensor G W (fun i ↦ basePointsRepresentation (topExteriorFactor G (W i)).carrier g (v i)) a := by
  induction d with
  | zero =>
      letI : Comodule k G k := Comodule.trivial (R := k) (C := G) (M := k)
      change basePointsRepresentation k g a = a
      exact basePointsRepresentation_eq_of_coact_eq_tmul_one a (Comodule.trivial_coact_apply _) g
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let v' : (i : Fin d) → (topExteriorFactor G (W' i)).carrier := fun i ↦ v i.succ
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G W'
      letI : Comodule k G (head.carrier ⊗[k] tail.carrier) := Comodule.tensor k G head.carrier tail.carrier
      let t := flagTensor G W' v' a
      let t' := flagTensor G W' (fun i ↦ basePointsRepresentation (topExteriorFactor G (W' i)).carrier g (v' i)) a
      change basePointsRepresentation (head.carrier ⊗[k] tail.carrier) g (v 0 ⊗ₜ[k] t) =
        basePointsRepresentation head.carrier g (v 0) ⊗ₜ[k] t'
      exact (basePointsRepresentation_tensor_tmul g (v 0) t).trans
        (congrArg (fun z ↦ basePointsRepresentation head.carrier g (v 0) ⊗ₜ[k] z) (ih W' v'))

section ExteriorAction

attribute [local instance] Comodule.exteriorPower

private theorem representsSpan_basePointsRepresentation (g : WithConv (G →ₐ[k] k))
    (r : ℕ) {x : ⋀[k]^r M} {S : Submodule k M} (hS : RepresentsSpan r x S) :
    RepresentsSpan r (basePointsRepresentation (⋀[k]^r M) g x)
      (S.map (basePointsRepresentation M g)) := by
  cases r with
  | zero =>
      change S = ⊥ at hS
      change S.map (basePointsRepresentation M g) = ⊥
      rw [hS, Submodule.map_bot]
  | succ r =>
      obtain ⟨v, rfl, rfl⟩ := hS
      refine ⟨fun i ↦ basePointsRepresentation M g (v i),
        (basePointsRepresentation_ιMulti g (r + 1) v).symm, ?_⟩
      rw [Set.range_comp', ← Submodule.map_span]

end ExteriorAction

/-- Every rational point of the whole stabilizer of an incident line preserves
one complete flag of subspaces on the representation. -/
theorem exists_flag_preserved_by_incidentStabilizer {d : ℕ} (b : Basis (Fin d) k M)
    (t : (exteriorFlagLine G b.flag).carrier) (ht : t ≠ 0)
    (hinc : Vanishes (flagIncidenceEquations G b.flag) t) :
    ∃ S : Fin (d + 1) → Submodule k M, Monotone S ∧
      (∀ i, Module.finrank k (S i) = i.val) ∧
      ∀ g : WithConv (G →ₐ[k] k),
        g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k G)
          ((k ∙ t).stabilizerHopfIdeal G) (CommAlgCat.of k k) →
          ∀ i, (S i).map (basePointsRepresentation M g) = S i := by
  obtain ⟨v, a, S, htv, _, hmono, hrep⟩ := (vanishes_flagIncidenceEquations_iff G b t ht).mp hinc
  refine ⟨S, hmono, fun i ↦ (hrep i).2.2.trans (finrank_basisFlag b i), ?_⟩
  intro g hg
  let w (i : Fin (d + 1)) := basePointsRepresentation (topExteriorFactor G (b.flag i)).carrier g (v i)
  have hw : basePointsRepresentation (exteriorFlagLine G b.flag).carrier g t =
      flagTensor G b.flag w a := by
    rw [htv]
    exact basePointsRepresentation_flagTensor G b.flag g v a
  have hw₀ : flagTensor G b.flag w a ≠ 0 := by
    rw [← hw, ← basePointEquiv_apply]
    exact fun hz ↦ ht ((basePointEquiv g).injective (hz.trans (map_zero _).symm))
  have hv₀ : flagTensor G b.flag v a ≠ 0 := htv ▸ ht
  have hmap := (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (H := G) (k ∙ t) g).mp hg
  rw [Submodule.map_span, Set.image_singleton, hw, htv] at hmap
  have hlines := factor_lines_eq_of_flagTensor_line_eq G b.flag w v a a hw₀ hv₀ hmap
  have hwfac := (flagTensor_nonzero_factors G b.flag w a hw₀).2
  intro i
  have htrans : RepresentsSpan (Module.finrank k (b.flag i)) (w i)
      ((S i).map (basePointsRepresentation M g)) :=
    representsSpan_basePointsRepresentation G g _ (hrep i).2.1
  exact representedSpan_eq_of_factor_line_eq (hwfac i) (hrep i).1 htrans (hrep i).2.1 (hlines i)

/-- Apply the same stabilizer statement to the unimodular vector in the witness closure. -/
theorem exists_flag_preserved_by_witnessClosureStabilizer [IsAlgClosed k]
    {d : ℕ} (b : Basis (Fin d) k M) (t : (exteriorFlagLine G b.flag).carrier)
    (ht : Module.IsUnimodular k t)
    (hz : projectiveOrbitMap (H := G) t ht (AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)) ∈
      closure (Set.range (projectiveOrbitMap (H := G) (exteriorFlagLine G b.flag).generator
        (exteriorFlagLine G b.flag).unimodular))) :
    ∃ S : Fin (d + 1) → Submodule k M, Monotone S ∧
      (∀ i, Module.finrank k (S i) = i.val) ∧
      ∀ g : WithConv (G →ₐ[k] k),
        g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k G)
          ((k ∙ t).stabilizerHopfIdeal G) (CommAlgCat.of k k) →
          ∀ i, (S i).map (basePointsRepresentation M g) = S i := by
  have ht₀ : t ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp ht
    intro h
    rw [h, map_zero] at hφ
    exact zero_ne_one hφ
  exact exists_flag_preserved_by_incidentStabilizer G b t ht₀
    (vanishes_flagIncidenceEquations_of_identity_mem_witnessClosure G b t ht hz)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagBoundaryStabilizer
