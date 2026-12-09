import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian

/-! Finite bases adapted to the lowering filtration.
All vectors stay in the same ambient representation space. -/
noncomputable section
open Module
universe u
namespace LocalDensityMass.LoweringBasis
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A complement extends the same ordered finite basis. -/
theorem extend_basis {S W : Submodule k V} (hSW : S ≤ W) {n : ℕ}
    (b : Basis (Fin n) k S) :
    ∃ m : ℕ, ∃ c : Basis (Fin (n+m)) k W,
      ∀ i : Fin n, (c (i.castAdd m)).val = (b i).val := by
  classical
  let P := S.comap W.subtype
  let e : P ≃ₗ[k] S := Submodule.comapSubtypeEquivOfLe hSW
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let d := Module.finBasis k Q
  let f := Submodule.prodEquivOfIsCompl P Q hQ
  let c := (((b.map e.symm).prod d).map f).reindex finSumFinEquiv
  refine ⟨finrank k Q,c,?_⟩
  intro i
  have hi : finSumFinEquiv.symm (i.castAdd (finrank k Q)) = Sum.inl i :=
    (finSumFinEquiv.symm_apply_eq).mpr (finSumFinEquiv_apply_left i).symm
  simp only [c,Basis.reindex_apply,hi,Basis.map_apply,Basis.prod_apply]
  change ((Submodule.prodEquivOfIsCompl P Q hQ) (e.symm (b i),0)).val = (b i).val
  rw [Submodule.coe_prodEquivOfIsCompl']
  change ((e.symm (b i)).val + (0 : W)).val = (b i).val
  rw [add_zero]
  exact congrArg Subtype.val (e.apply_symm_apply (b i))

/-- Prefix span in the ambient space. No detached coordinate model. -/
def initialSpan {S : Submodule k V} {n : ℕ} (b : Basis (Fin n) k S) (j : ℕ) : Submodule k V :=
  Submodule.span k {x | ∃ i : Fin n, i.val < j ∧ (b i).val = x}

omit [Module.Finite k V] in
/-- The first n extended vectors span exactly the subspace. -/
theorem initialSpan_eq {S W : Submodule k V} {n m : ℕ}
    (b : Basis (Fin n) k S) (c : Basis (Fin (n+m)) k W)
    (hc : ∀ i : Fin n, (c (i.castAdd m)).val = (b i).val) : initialSpan c n = S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    let i : Fin n := ⟨j.val,hj⟩
    have he : j = i.castAdd m := Fin.ext rfl
    rw [he,hc]
    exact (b i).property
  · intro x hx
    have he := congrArg S.subtype (b.sum_repr ⟨x,hx⟩)
    simp only [map_sum,map_smul] at he
    change S.subtype ⟨x,hx⟩ ∈ _
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨i.castAdd m,i.isLt,hc i⟩

end LocalDensityMass.LoweringBasis
