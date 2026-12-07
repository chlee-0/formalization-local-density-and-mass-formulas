import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagGeneratorTransport

/-! # Rational point action on the exterior flag tensor -/

noncomputable section

open AlgebraicGeometry Module WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagRationalAction

open TauCeti TauCeti.Comodule
open BorelQuotientProperSupplier ExteriorFlagEquations ExteriorFlagIncidence
  ExteriorFlagGeneratorTransport
open TensorProductEquations (Vanishes)

universe u

section BasePoint

variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommMonoid V] [Module k V] [Comodule k H V]

/-- The group action over the base-field on the module. -/
def basePointEquiv (g : WithConv (H →ₐ[k] k)) : V ≃ₗ[k] V :=
  (TensorProduct.lid k V).symm.trans
    ((pointsAction (A := k) V g).trans (TensorProduct.lid k V))

theorem basePointEquiv_apply (g : WithConv (H →ₐ[k] k)) (v : V) :
    basePointEquiv g v = basePointsRepresentation V g v := by
  have h := LinearMap.congr_fun (pointsAction_toLinearMap (A := k) V g) (1 ⊗ₜ[k] v)
  simpa only [basePointEquiv, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, LinearEquiv.coe_coe] using
    (congrArg (TensorProduct.lid k V) h).trans (basePointsRepresentation_apply g v).symm

private theorem endOfPoint_base_tmul (g : WithConv (H →ₐ[k] k)) (v : V) :
    endOfPoint V g.ofConv (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] basePointsRepresentation V g v := by
  apply (TensorProduct.lid k V).injective
  simpa only [TensorProduct.lid_tmul, one_smul] using (basePointsRepresentation_apply g v).symm

end BasePoint

section ExteriorPower

variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V]

attribute [local instance] Comodule.exteriorPower

/-- A base-valued point sends a pure wedge to the wedge of its translates. -/
theorem basePointsRepresentation_ιMulti (g : WithConv (H →ₐ[k] k)) (n : ℕ) (v : Fin n → V) :
    basePointsRepresentation (⋀[k]^n V) g (_root_.exteriorPower.ιMulti k n v) =
      _root_.exteriorPower.ιMulti k n (fun i ↦ basePointsRepresentation V g (v i)) := by
  have h := baseChange_subtype_endOfPoint_ιMulti (R := k) (M := V) n g.ofConv (1 : k) v
  simp only [endOfPoint_base_tmul, LinearMap.baseChange_tmul, Submodule.subtype_apply, one_smul] at h
  let z (i : Fin n) := ExteriorAlgebra.ι k (basePointsRepresentation V g (v i))
  have hprod := map_list_prod
    (Algebra.TensorProduct.includeRight (R := k) (A := k) (B := ExteriorAlgebra k V)) (List.ofFn z)
  simp only [Algebra.TensorProduct.includeRight_apply, List.map_ofFn, Function.comp_def] at hprod
  apply Subtype.ext
  apply (TensorProduct.lid k (ExteriorAlgebra k V)).symm.injective
  simp only [TensorProduct.lid_symm_apply, _root_.exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply]
  exact h.trans hprod.symm

end ExteriorPower

section Tensor

variable {k H V W : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommMonoid V] [Module k V] [Comodule k H V]
  [AddCommMonoid W] [Module k W] [Comodule k H W]

attribute [local instance] Comodule.tensor

/-- The base-field action on the diagonal coaction acts factorwise. -/
theorem basePointsRepresentation_tensor_tmul (g : WithConv (H →ₐ[k] k)) (v : V) (w : W) :
    basePointsRepresentation (V ⊗[k] W) g (v ⊗ₜ[k] w) =
      basePointsRepresentation V g v ⊗ₜ[k] basePointsRepresentation W g w := by
  have h := endOfPoint_tensor_tmul (R := k) g.ofConv (1 : k) (1 : k) v w
  simp only [one_mul, endOfPoint_base_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul] at h
  apply (TensorProduct.lid k (V ⊗[k] W)).symm.injective
  simpa only [TensorProduct.lid_symm_apply] using h.symm

end Tensor

section Flag

variable {k M : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The translate of a chosen factor represents the translated basis prefix. -/
theorem representsSpan_basePoint_basisFlagGenerator {d : ℕ} (b : Basis (Fin d) k M)
    (g : WithConv (G →ₐ[k] k)) (j : Fin (d + 1)) :
    RepresentsSpan (Module.finrank k (b.flag j))
      (basePointsRepresentation (topExteriorFactor G (b.flag j)).carrier g
        (topExteriorFactor G (b.flag j)).generator) ((b.map (basePointEquiv g)).flag j) := by
  let n := Module.finrank k (b.flag j)
  let v := basisFlagPrefix b j
  let x : ⋀[k]^n M := (topExteriorFactor G (b.flag j)).generator
  letI : Comodule k G (⋀[k]^n M) := Comodule.exteriorPower k G M n
  let e : M ≃ₗ[k] M := basePointEquiv g
  change RepresentsSpan n (basePointsRepresentation (⋀[k]^n M) g x) ((b.map e).flag j)
  obtain ⟨c, _, hgen⟩ := basisFlagGenerator_eq_smul_wedge G b j
  have hx : x = c • _root_.exteriorPower.ιMulti k n v := hgen
  have hmap : basePointsRepresentation (⋀[k]^n M) g x =
      _root_.exteriorPower.map n e.toLinearMap x := by
    rw [hx]
    simp only [map_smul, basePointsRepresentation_ιMulti, _root_.exteriorPower.map_apply_ιMulti,
      Function.comp_def, LinearEquiv.coe_coe, e, basePointEquiv_apply]
  rw [hmap]
  exact representsSpan_map_basisFlagGenerator G b e j

/-- The translate of the chosen flag tensor is the tensor of the chosen factor translates. -/
theorem basePointsRepresentation_exteriorFlagGenerator {d : ℕ}
    (W : Fin d → Submodule k M) (g : WithConv (G →ₐ[k] k)) :
    basePointsRepresentation (exteriorFlagLine G W).carrier g (exteriorFlagLine G W).generator =
      flagTensor G W (fun i ↦ basePointsRepresentation (topExteriorFactor G (W i)).carrier g
        (topExteriorFactor G (W i)).generator) 1 := by
  induction d with
  | zero =>
      letI : Comodule k G k := Comodule.trivial (R := k) (C := G) (M := k)
      change basePointsRepresentation k g (1 : k) = 1
      exact basePointsRepresentation_eq_of_coact_eq_tmul_one 1 (Comodule.trivial_coact_apply _) g
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G W'
      let v := head.generator
      let w := tail.generator
      letI : Comodule k G (head.carrier ⊗[k] tail.carrier) := Comodule.tensor k G head.carrier tail.carrier
      let w' := flagTensor G W' (fun i ↦ basePointsRepresentation (topExteriorFactor G (W' i)).carrier g
        (topExteriorFactor G (W' i)).generator) 1
      change basePointsRepresentation (head.carrier ⊗[k] tail.carrier) g (v ⊗ₜ[k] w) =
        basePointsRepresentation head.carrier g v ⊗ₜ[k] w'
      exact (basePointsRepresentation_tensor_tmul g v w).trans
        (congrArg (fun t ↦ basePointsRepresentation head.carrier g v ⊗ₜ[k] t) (ih W'))

/-- Every rational translate of the chosen flag tensor satisfies its incidence equations. -/
theorem vanishes_flagIncidenceEquations_basePoint {d : ℕ} (b : Basis (Fin d) k M)
    (g : WithConv (G →ₐ[k] k)) :
    Vanishes (flagIncidenceEquations G b.flag)
      (basePointsRepresentation (exteriorFlagLine G b.flag).carrier g (exteriorFlagLine G b.flag).generator) := by
  let L := exteriorFlagLine G b.flag
  let t := basePointsRepresentation L.carrier g L.generator
  let v (i : Fin (d + 1)) := basePointsRepresentation (topExteriorFactor G (b.flag i)).carrier g
    (topExteriorFactor G (b.flag i)).generator
  let e : M ≃ₗ[k] M := basePointEquiv g
  have hn : L.generator ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp L.unimodular
    intro h
    rw [h, map_zero] at hφ
    exact zero_ne_one hφ
  have ht : t ≠ 0 := by
    intro h
    apply hn
    apply (basePointEquiv (V := L.carrier) g).injective
    rw [map_zero, basePointEquiv_apply]
    exact h
  have heq : t = flagTensor G b.flag v 1 := basePointsRepresentation_exteriorFlagGenerator G b.flag g
  have htv : flagTensor G b.flag v 1 ≠ 0 := fun h ↦ ht (heq.trans h)
  have ⟨_, hv⟩ := flagTensor_nonzero_factors G b.flag v 1 htv
  apply (vanishes_flagIncidenceEquations_iff G b t ht).mpr
  refine ⟨v, 1, (b.map e).flag, heq, one_ne_zero, (b.map e).flag_mono, fun j ↦ ?_⟩
  have hr : RepresentsSpan (Module.finrank k (b.flag j)) (v j) ((b.map e).flag j) :=
    representsSpan_basePoint_basisFlagGenerator G b g j
  exact ⟨hv j, hr, representsSpan_finrank (hv j) hr⟩

/-- The projective orbit image of a rational group point lies in the closed incidence locus. -/
theorem projectiveOrbitMap_kernelPoint_mem_flagIncidenceLocus {d : ℕ} (b : Basis (Fin d) k M)
    (g : WithConv (G →ₐ[k] k)) :
    projectiveOrbitMap (H := G) (exteriorFlagLine G b.flag).generator
      (exteriorFlagLine G b.flag).unimodular (AlgHom.kernelPoint g.ofConv) ∈
        flagIncidenceLocus G b.flag := by
  let L := exteriorFlagLine G b.flag
  let z := projectiveOrbitMap (H := G) L.generator L.unimodular (AlgHom.kernelPoint g.ofConv)
  have h := vanishes_flagIncidenceEquations_basePoint G b g
  change flagIncidenceEquations G b.flag ⊆ (↑z.asHomogeneousIdeal : Set _)
  intro p hp
  exact (mem_projectiveOrbitMap_kernelPoint_iff (H := G) L.generator L.unimodular g
    (flagIncidenceEquations_homogeneous G b.flag hp)).mpr (h p hp)

end Flag

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagRationalAction
