import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantGroupMap

/-! Binary products of commuting involutions, including empty indices. -/
noncomputable section
open scoped BigOperators
universe u v
namespace LocalDensityMass.BinaryReflection
variable {C : Type u} [CommGroup C]

def bitHom (c : C) (hc : c*c=1) : Multiplicative (ZMod 2) →* C where
  toFun b := if b = 1 then 1 else c
  map_one' := if_pos rfl
  map_mul' x y := by
    change ZMod 2 at x y
    change (if x+y=0 then (1:C) else c) = (if x=0 then 1 else c)*(if y=0 then 1 else c)
    have cases2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
      have hz := ZMod.val_lt z
      have hv : z.val = 0 ∨ z.val = 1 := by omega
      rcases hv with hv | hv
      · exact Or.inl ((ZMod.val_eq_zero z).mp hv)
      · exact Or.inr ((ZMod.val_eq_one (by decide : 1 < 2) z).mp hv)
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl <;>
      simp only [zero_add, add_zero, h11, if_pos rfl, if_neg h10, ite_true, one_mul, mul_one, hc]

variable {I : Type v} [Fintype I] [DecidableEq I]
def productHom (c : I → C) (hc : ∀ i, c i*c i=1) :
    ULift.{u} (I → Multiplicative (ZMod 2)) →* C where
  toFun b := ∏ i, bitHom (c i) (hc i) (b.down i)
  map_one' := by simp
  map_mul' x y := by simp only [ULift.mul_down,Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

def basis (i : I) : ULift.{u} (I → Multiplicative (ZMod 2)) :=
  ULift.up (fun j => if j=i then Multiplicative.ofAdd (1 : ZMod 2) else 1)

theorem productHom_basis (c : I → C) (hc : ∀ i,c i*c i=1) (i : I) :
    productHom c hc (basis i) = c i := by
  classical
  change (∏ j, bitHom (c j) (hc j) (if j=i then Multiplicative.ofAdd (1 : ZMod 2) else 1)) = c i
  simp [bitHom]

omit [Fintype I] in
theorem basis_mul_self (i : I) : (basis i : ULift.{u} (I → Multiplicative (ZMod 2))) * basis i = 1 := by
  apply ULift.ext
  funext j
  change (if j=i then Multiplicative.ofAdd (1:ZMod 2) else 1) *
    (if j=i then Multiplicative.ofAdd (1:ZMod 2) else 1) = 1
  split_ifs
  · change (1+1:ZMod 2)=0
    rfl
  · exact one_mul 1

theorem bits_product (b : ULift.{u} (I → Multiplicative (ZMod 2))) :
    (∏ i, bitHom (basis i) (basis_mul_self i) (b.down i)) = b := by
  apply ULift.ext
  funext j
  let e : ULift.{u} (I → Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2) :=
    { toFun := fun x => x.down j, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change e (∏ i, bitHom (basis i) _ (b.down i)) = b.down j
  rw [map_prod]
  change (∏ i, (bitHom (basis i) _ (b.down i)).down j) = b.down j
  simp only [bitHom,MonoidHom.coe_mk,OneHom.coe_mk]
  simp only [basis]
  have h : ∀ i, (if b.down i = 1 then (1 : ULift.{u} (I → Multiplicative (ZMod 2))) else
    ULift.up (fun j => if j=i then Multiplicative.ofAdd (1 : ZMod 2) else 1)).down j =
      if i=j then b.down j else 1 := by
    intro i
    by_cases hij : i=j
    · subst i
      by_cases hb : b.down j=1
      · simp [hb]
      · have hb1 : b.down j=Multiplicative.ofAdd (1 : ZMod 2) := by
          have hcases : ∀ x : ZMod 2, x=0 ∨ x=1 := by
            intro x
            have hx := ZMod.val_lt x
            have hv : x.val = 0 ∨ x.val = 1 := by omega
            rcases hv with hv | hv
            · exact Or.inl ((ZMod.val_eq_zero x).mp hv)
            · exact Or.inr ((ZMod.val_eq_one (by decide : 1 < 2) x).mp hv)
          rcases hcases (b.down j).toAdd with hx|hx
          · exact False.elim (hb hx)
          · exact hx
        simp [hb1]
    · rw [if_neg hij]
      by_cases hb : b.down i=1
      · rw [if_pos hb]
        rfl
      · rw [if_neg hb]
        change (if j=i then Multiplicative.ofAdd (1:ZMod 2) else 1)=1
        rw [if_neg (Ne.symm hij)]
  simp_rw [h]
  simp
end LocalDensityMass.BinaryReflection
