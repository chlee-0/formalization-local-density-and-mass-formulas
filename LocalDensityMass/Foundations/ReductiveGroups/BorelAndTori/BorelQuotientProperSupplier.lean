import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveModel
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelStableFlag
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import TauCeti.LinearAlgebra.Unimodular
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Whole stabilizers of exterior flag lines

The tensor step of the flag-line construction preserves the whole
stabilizer ideal. Normalized dual functionals recover the factor lines
over arbitrary value algebras. The recursive carrier tensors the top
exterior ranges of a family of subspaces and retains their whole
stabilizer intersection.
-/

noncomputable section

open TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelQuotientProperSupplier

section TensorLines

variable {A X Y : Type*} [CommRing A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y]

private theorem mem_factor_lines_of_tmul_mem {x x' : X} {y y' : Y}
    (hx' : Module.IsUnimodular A x') (hy' : Module.IsUnimodular A y')
    (h : x' ⊗ₜ[A] y' ∈ A ∙ (x ⊗ₜ[A] y)) : x' ∈ A ∙ x ∧ y' ∈ A ∙ y := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hx'
  obtain ⟨ψ, hψ⟩ := Module.isUnimodular_iff.mp hy'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  constructor
  · let e := (TensorProduct.rid A X).toLinearMap.comp (TensorProduct.map LinearMap.id ψ)
    have he := congrArg e hc
    refine Submodule.mem_span_singleton.mpr ⟨c * ψ y, ?_⟩
    simpa only [e, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, hψ, one_smul, mul_smul] using he
  · let e := (TensorProduct.lid A Y).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
    have he := congrArg e hc
    refine Submodule.mem_span_singleton.mpr ⟨c * φ x, ?_⟩
    simpa only [e, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφ, one_smul, mul_smul] using he

private theorem tmul_mem_of_mem_factor_lines {x x' : X} {y y' : Y}
    (hx : x' ∈ A ∙ x) (hy : y' ∈ A ∙ y) : x' ⊗ₜ[A] y' ∈ A ∙ (x ⊗ₜ[A] y) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact Submodule.mem_span_singleton.mpr ⟨a * b, by
    rw [mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    exact congrArg (fun z : X ↦ z ⊗ₜ[A] y) (smul_comm a b x)⟩

/-- The line of a pure tensor of unimodular factors determines both factor lines. -/
private theorem span_tmul_eq_iff {x x' : X} {y y' : Y}
    (hx : Module.IsUnimodular A x) (hy : Module.IsUnimodular A y)
    (hx' : Module.IsUnimodular A x') (hy' : Module.IsUnimodular A y') :
    A ∙ (x' ⊗ₜ[A] y') = A ∙ (x ⊗ₜ[A] y) ↔ A ∙ x' = A ∙ x ∧ A ∙ y' = A ∙ y := by
  simp only [le_antisymm_iff, Submodule.span_singleton_le_iff_mem]
  exact ⟨fun ⟨h, h'⟩ ↦
    let ⟨hx₁, hy₁⟩ := mem_factor_lines_of_tmul_mem hx' hy' h
    let ⟨hx₂, hy₂⟩ := mem_factor_lines_of_tmul_mem hx hy h'
    ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩,
    fun ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ ↦
      ⟨tmul_mem_of_mem_factor_lines hx₁ hy₁, tmul_mem_of_mem_factor_lines hx₂ hy₂⟩⟩

end TensorLines

section BaseChange

variable {k A V W : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem tensor_line_comparison
    (x : V) (y : W) (hx : Module.IsUnimodular k x) (hy : Module.IsUnimodular k y)
    (gV : A ⊗[k] V ≃ₗ[A] A ⊗[k] V) (gW : A ⊗[k] W ≃ₗ[A] A ⊗[k] W)
    (gVW : A ⊗[k] (V ⊗[k] W) →ₗ[A] A ⊗[k] (V ⊗[k] W))
    (hact : (TensorProduct.AlgebraTensorModule.distribBaseChange k A V W).symm
        (gV (1 ⊗ₜ[k] x) ⊗ₜ[A] gW (1 ⊗ₜ[k] y)) = gVW (1 ⊗ₜ[k] (x ⊗ₜ[k] y))) :
    ((k ∙ (x ⊗ₜ[k] y)).baseChange A).map gVW = (k ∙ (x ⊗ₜ[k] y)).baseChange A ↔
      ((k ∙ x).baseChange A).map gV.toLinearMap = (k ∙ x).baseChange A ∧
      ((k ∙ y).baseChange A).map gW.toLinearMap = (k ∙ y).baseChange A := by
  let e := TensorProduct.AlgebraTensorModule.distribBaseChange k A V W
  have he : e (gVW (1 ⊗ₜ[k] (x ⊗ₜ[k] y))) =
      gV (1 ⊗ₜ[k] x) ⊗ₜ[A] gW (1 ⊗ₜ[k] y) := by
    simpa only [e, LinearEquiv.apply_symm_apply] using (congrArg e hact).symm
  have hbase : e (1 ⊗ₜ[k] (x ⊗ₜ[k] y)) = (1 ⊗ₜ[k] x) ⊗ₜ[A] (1 ⊗ₜ[k] y) := by
    simp only [e, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
  have hxA := hx.one_tmul (S := A)
  have hyA := hy.one_tmul (S := A)
  have hV : Module.IsUnimodular A (gV (1 ⊗ₜ[k] x)) := by
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hxA
    exact Module.isUnimodular_of_apply_eq_one
      (f := φ.comp gV.symm.toLinearMap) (by simpa using hφ)
  have hW : Module.IsUnimodular A (gW (1 ⊗ₜ[k] y)) := by
    obtain ⟨ψ, hψ⟩ := Module.isUnimodular_iff.mp hyA
    exact Module.isUnimodular_of_apply_eq_one
      (f := ψ.comp gW.symm.toLinearMap) (by simpa using hψ)
  simp only [Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
    Submodule.map_span, LinearEquiv.coe_coe]
  rw [← (Submodule.map_injective_of_injective
    (f := e.toLinearMap) e.injective).eq_iff]
  simp only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, he, hbase]
  exact span_tmul_eq_iff hxA hyA hV hW

end BaseChange

universe u

attribute [local instance] TauCeti.Comodule.tensor

/-- The whole stabilizer of a tensor of two unimodular lines is the
intersection of their stabilizers, expressed as a supremum of Hopf ideals. -/
theorem stabilizerHopfIdeal_span_tmul_eq_sup {k V W : Type u} [Field k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k)
    [AddCommGroup V] [Module k V] [Comodule k G V]
    [AddCommGroup W] [Module k W] [Comodule k G W]
    (x : V) (y : W) (hx : Module.IsUnimodular k x) (hy : Module.IsUnimodular k y) :
    (k ∙ (x ⊗ₜ[k] y)).stabilizerHopfIdeal G =
      (k ∙ x).stabilizerHopfIdeal G ⊔ (k ∙ y).stabilizerHopfIdeal G := by
  apply BorelProjectiveModel.line_stabilizer_eq
  intro A g
  let J := (k ∙ x).stabilizerHopfIdeal G ⊔ (k ∙ y).stabilizerHopfIdeal G
  have hker : J.toIdeal ≤ RingHom.ker g.ofConv ↔ ∀ z ∈ J, g.ofConv z = 0 :=
    ⟨fun h z hz ↦ RingHom.mem_ker.mp (h hz), fun h z hz ↦ RingHom.mem_ker.mpr (h z hz)⟩
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, ← hker]
  dsimp only [J]
  rw [HopfIdeal.sup_toIdeal, sup_le_iff,
    (k ∙ x).stabilizerHopfIdeal_le_ker_iff g, (k ∙ y).stabilizerHopfIdeal_le_ker_iff g]
  have hV : (pointsAction V g).toLinearMap = endOfPoint V g.ofConv :=
    pointsAction_toLinearMap V g
  have hW : (pointsAction W g).toLinearMap = endOfPoint W g.ofConv :=
    pointsAction_toLinearMap W g
  rw [← hV, ← hW]
  refine (tensor_line_comparison x y hx hy (pointsAction V g) (pointsAction W g)
    (endOfPoint (V ⊗[k] W) g.ofConv) ?_).symm
  simpa only [← LinearEquiv.coe_toLinearMap, hV, hW, one_mul] using
    (endOfPoint_tensor_tmul (R := k) (H := G) g.ofConv (1 : A) (1 : A) x y)


private theorem tmul_unimodular {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {x : V} {y : W}
    (hx : Module.IsUnimodular k x) (hy : Module.IsUnimodular k y) :
    Module.IsUnimodular k (x ⊗ₜ[k] y) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hx
  obtain ⟨ψ, hψ⟩ := Module.isUnimodular_iff.mp hy
  exact Module.isUnimodular_of_apply_eq_one
    (f := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map φ ψ))
    (by simp [hφ, hψ])

private theorem iSup_flag_succ {d : ℕ} {α : Type*} [CompleteLattice α]
    (f : Fin (d + 1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin d, f i.succ := by
  apply le_antisymm
  · apply iSup_le
    intro i
    refine Fin.cases le_sup_left (fun j ↦ ?_) i
    exact (le_iSup (fun l : Fin d ↦ f l.succ) j).trans le_sup_right
  · exact sup_le (le_iSup f 0) (iSup_le fun j ↦ le_iSup f j.succ)

private theorem iSup_hopfIdeal_succ {d : ℕ} {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] (f : Fin (d + 1) → HopfIdeal k H) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin d, f i.succ := by
  have h : (⨆ i, f i).toIdeal = (f 0 ⊔ ⨆ i : Fin d, f i.succ).toIdeal := by
    simpa only [HopfIdeal.sup_toIdeal, HopfIdeal.iSup_toIdeal] using
      iSup_flag_succ (fun i ↦ (f i).toIdeal)
  exact le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp h.le) (HopfIdeal.toIdeal_le_toIdeal.mp h.ge)

/-- A unimodular generator in a finite comodule. The carrier records the
comodule structure used in the whole stabilizer. -/
structure FiniteComoduleLine (k : Type u) [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [comodule : Comodule k G carrier]
  [finite : Module.Finite k carrier]
  generator : carrier
  unimodular : Module.IsUnimodular k generator

attribute [instance] FiniteComoduleLine.addCommGroup FiniteComoduleLine.module
  FiniteComoduleLine.comodule FiniteComoduleLine.finite

section ExteriorFlag

variable {k M : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

private theorem exists_topExterior_generator (W : Submodule k M) :
    ∃ x : ⋀[k]^(Module.finrank k W) M, Module.IsUnimodular k x ∧
      LinearMap.range (_root_.exteriorPower.map (Module.finrank k W) W.subtype) = k ∙ x := by
  letI : AddCommGroup (⋀[k]^(Module.finrank k W) M) := Module.addCommMonoidToAddCommGroup k
  apply BorelProjectiveModel.exists_unimodular_generator
  rw [TauCeti.exteriorPower.finrank_range_map W.injective_subtype, Nat.choose_self]

/-- The line of the top exterior image of the given subspace in the ambient exterior power. -/
noncomputable def topExteriorFactor (W : Submodule k M) : FiniteComoduleLine k G where
  carrier := ⋀[k]^(Module.finrank k W) M
  addCommGroup := Module.addCommMonoidToAddCommGroup k
  module := inferInstance
  comodule := Comodule.exteriorPower k G M (Module.finrank k W)
  finite := inferInstance
  generator := (exists_topExterior_generator W).choose
  unimodular := (exists_topExterior_generator W).choose_spec.1

/-- The chosen factor generator spans the image of the top exterior power. -/
theorem topExteriorFactor_generator_range (W : Submodule k M) :
    LinearMap.range (_root_.exteriorPower.map (Module.finrank k W) W.subtype) =
      k ∙ ((topExteriorFactor G W).generator : ⋀[k]^(Module.finrank k W) M) :=
  (exists_topExterior_generator W).choose_spec.2

/-- The factor line has the same whole stabilizer ideal as its subspace. -/
theorem topExteriorFactor_stabilizer (W : Submodule k M) :
    (k ∙ (topExteriorFactor G W).generator).stabilizerHopfIdeal G = W.stabilizerHopfIdeal G := by
  letI : AddCommGroup (⋀[k]^(Module.finrank k W) M) := Module.addCommMonoidToAddCommGroup k
  letI : Comodule k G (⋀[k]^(Module.finrank k W) M) :=
    Comodule.exteriorPower k G M (Module.finrank k W)
  change (k ∙ (exists_topExterior_generator W).choose).stabilizerHopfIdeal G = _
  apply BorelProjectiveModel.line_stabilizer_eq
  intro A g
  have hker : (W.stabilizerHopfIdeal G).toIdeal ≤ RingHom.ker g.ofConv ↔
      ∀ z ∈ W.stabilizerHopfIdeal G, g.ofConv z = 0 :=
    ⟨fun h z hz ↦ RingHom.mem_ker.mp (h hz), fun h z hz ↦ RingHom.mem_ker.mpr (h z hz)⟩
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, ← hker,
    W.stabilizerHopfIdeal_le_ker_iff g, ← (exists_topExterior_generator W).choose_spec.2]
  exact (map_endOfPoint_baseChange_range_exteriorPowerMap_finrank_eq_iff W A g).symm

/-- Tensor the top exterior lines in flag order, with the trivial line as
the empty tensor. The carrier and its coaction unfold as the finite tensor product. -/
noncomputable def exteriorFlagLine : {d : ℕ} → (Fin d → Submodule k M) → FiniteComoduleLine k G
  | 0, _ =>
      { carrier := k
        addCommGroup := inferInstance
        module := inferInstance
        comodule := Comodule.trivial (R := k) (C := G) (M := k)
        finite := inferInstance
        generator := 1
        unimodular := Module.isUnimodular_of_apply_eq_one (f := LinearMap.id) rfl }
  | d + 1, W =>
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine (fun i : Fin d ↦ W i.succ)
      { carrier := head.carrier ⊗[k] tail.carrier
        addCommGroup := inferInstance
        module := inferInstance
        comodule := Comodule.tensor k G head.carrier tail.carrier
        finite := inferInstance
        generator := head.generator ⊗ₜ[k] tail.generator
        unimodular := tmul_unimodular head.unimodular tail.unimodular }

/-- The whole stabilizer of the tensor of exterior flag lines is
the intersection of the subspace stabilizers. -/
theorem exteriorFlagLine_stabilizer {d : ℕ} (W : Fin d → Submodule k M) :
    (k ∙ (exteriorFlagLine G W).generator).stabilizerHopfIdeal G =
      ⨆ i, (W i).stabilizerHopfIdeal G := by
  induction d with
  | zero =>
      letI : Comodule k G k := Comodule.trivial (R := k) (C := G) (M := k)
      change (k ∙ (1 : k)).stabilizerHopfIdeal G = ⨆ i, (W i).stabilizerHopfIdeal G
      have hspan : k ∙ (1 : k) = ⊤ := by
        apply top_unique
        intro z _
        exact Submodule.mem_span_singleton.mpr ⟨z, by simp⟩
      rw [hspan, iSup_of_empty]
      apply (Submodule.stabilizerHopfIdeal_eq_bot_iff _).mpr
      intro z hz
      refine ⟨(⟨z, hz⟩ : (⊤ : Submodule k k)) ⊗ₜ[k] (1 : G), ?_⟩
      simp only [Comodule.trivial_coact_apply, TensorProduct.map_tmul, Submodule.subtype_apply,
        LinearMap.id_apply]
  | succ d ih =>
      refine Eq.trans ?_ (iSup_hopfIdeal_succ (fun i : Fin (d + 1) ↦
        (W i).stabilizerHopfIdeal G)).symm
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G (fun i : Fin d ↦ W i.succ)
      change (k ∙ (head.generator ⊗ₜ[k] tail.generator)).stabilizerHopfIdeal G = _
      exact (stabilizerHopfIdeal_span_tmul_eq_sup G _ _ head.unimodular tail.unimodular).trans
        (congrArg₂ (fun I J : HopfIdeal k G ↦ I ⊔ J)
          (topExteriorFactor_stabilizer G (W 0)) (ih (fun i : Fin d ↦ W i.succ)))

/-- The placed Borel-stable flag gives a tensor line with the same whole Borel ideal. -/
theorem exists_borel_exteriorFlagLine [IsAlgClosed k] (B : HopfIdeal k G)
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (m : M) (hm : Module.IsUnimodular k m) (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (1 + n)) k M),
      b.flag (0 : Fin (1 + n)).succ = k ∙ m ∧
      (k ∙ (exteriorFlagLine G b.flag).generator).stabilizerHopfIdeal G = B := by
  obtain ⟨n, b, hfirst, _, hflag, _⟩ := BorelStableFlag.exists_borel_stable_flag G B hB m hm hline
  exact ⟨n, b, hfirst, (exteriorFlagLine_stabilizer G b.flag).trans hflag⟩

end ExteriorFlag

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelQuotientProperSupplier
