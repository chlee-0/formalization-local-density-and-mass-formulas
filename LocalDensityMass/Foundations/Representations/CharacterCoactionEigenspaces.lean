import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian

/-! Milne4.25/16.30:independent whole character eigenspaces and finite
nonzero support. No diagonalizable-coordinate basis or eigenbasis is given. -/
noncomputable section
open Module Coalgebra
open scoped TensorProduct
universe u
namespace LocalDensityMass.CharacterCoaction
open FiniteCoordinateSubcomodule
variable {k C V : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V]
local instance : DecidableEq (GroupLike k C) := Classical.decEq _

/-- Dual coordinate on the span of all group-like elements,
extended to the whole coordinate vector space. -/
def characterCoordinate (a : GroupLike k C) : C →ₗ[k] k :=
  Classical.choose (LinearMap.exists_extend
    ((Finsupp.lapply a : (GroupLike k C →₀ k) →ₗ[k] k).comp
      (linearIndep_groupLikeVal (R := k) (A := C)).repr))

/-- The extension retains every character coefficient exactly. -/
theorem characterCoordinate_apply (a b : GroupLike k C) :
    characterCoordinate a b.val = if a = b then 1 else 0 := by
  classical
  let hi := linearIndep_groupLikeVal (R := k) (A := C)
  let x : Submodule.span k (Set.range (GroupLike.val (R := k) (A := C))) :=
    ⟨b.val,Submodule.subset_span ⟨b,rfl⟩⟩
  have he := LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend
    ((Finsupp.lapply a : (GroupLike k C →₀ k) →ₗ[k] k).comp hi.repr))) x
  change characterCoordinate a b.val = hi.repr x a at he
  rw [hi.repr_eq_single b x rfl] at he
  simpa only [Finsupp.single_apply,eq_comm] using he

variable (δ : V →ₗ[k] V ⊗[k] C)

/-- The entire character eigenspace, not only field-point eigen equations. -/
def space (a : GroupLike k C) : Submodule k V :=
  LinearMap.ker (δ - (TensorProduct.mk k V C).flip a.val)

theorem mem_space (a : GroupLike k C) (v : V) :
    v ∈ space δ a ↔ δ v = v ⊗ₜ[k] a.val := by
  change δ v - v ⊗ₜ[k] a.val = 0 ↔ _
  exact sub_eq_zero

/-- Functional projection is used only on character subspaces. -/
def projector (a : GroupLike k C) : Module.End k V := (slice (characterCoordinate a)).comp δ

theorem projector_space (a b : GroupLike k C) (v : V) (hv : v ∈ space δ b) :
    projector δ a v = if a = b then v else 0 := by
  classical
  change slice (characterCoordinate a) (δ v) = _
  rw [(mem_space δ b v).mp hv,slice_tmul,characterCoordinate_apply]
  split_ifs <;> simp

/-- The sum of ALL whole character eigenspaces is direct. -/
theorem spaces_independent : iSupIndep (space δ) := by
  classical
  rw [iSupIndep_def]
  intro a
  have hk : (⨆ (b : GroupLike k C) (_ : b ≠ a), space δ b) ≤ LinearMap.ker (projector δ a) := by
    apply iSup_le
    intro b
    apply iSup_le
    intro hb v hv
    change projector δ a v = 0
    simpa only [if_neg hb.symm] using projector_space δ a b v hv
  rw [disjoint_iff,Submodule.eq_bot_iff]
  intro v hv
  have hfix : projector δ a v = v := by simpa using projector_space δ a a v hv.1
  have hz : projector δ a v = 0 := hk hv.2
  exact hfix.symm.trans hz

/-- A nonzero vector determines its whole character uniquely. -/
theorem character_unique (a b : GroupLike k C) (v : V) (hv : v ≠ 0)
    (ha : v ∈ space δ a) (hb : v ∈ space δ b) : a = b := by
  classical
  by_contra hab
  have hx := projector_space δ a a v ha
  have hy := projector_space δ a b v hb
  simp only [if_pos rfl] at hx
  simp only [if_neg hab] at hy
  exact hv (hx.symm.trans hy)

/-- Type of characters whose whole eigenspace is nonzero. -/
def Weight := {a : GroupLike k C // space δ a ≠ ⊥}

/-- A finite-dimensional representation has finite nonzero character support,
even if no character eigenspace spans the representation or is nonzero. -/
theorem finite_weights [Module.Finite k V] : Finite (Weight δ) := by
  classical
  let v : Weight δ → V := fun a => Classical.choose ((Submodule.ne_bot_iff _).mp a.property)
  have hv (a : Weight δ) : v a ∈ space δ a.val ∧ v a ≠ 0 :=
    Classical.choose_spec ((Submodule.ne_bot_iff _).mp a.property)
  have hind : iSupIndep (fun a : Weight δ => space δ a.val) :=
    (spaces_independent δ).comp Subtype.val_injective
  have hi : LinearIndependent k v :=
    iSupIndep.linearIndependent (fun a : Weight δ => space δ a.val) hind (v := v)
      (fun a => (hv a).1) (fun a => (hv a).2)
  exact hi.finite
end LocalDensityMass.CharacterCoaction
