import Mathlib.LinearAlgebra.Determinant

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

variable {F : Type*} [Field F]
  {I J I' J' M N : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Simultaneous reindexing of the two column families preserves the
relative determinant, including the normal columns. -/
theorem choFinal_ratio_reindex
    (bM : Module.Basis (I ⊕ J) F M) (bU : Module.Basis J F N)
    (eI : I ≃ I') (eJ : J ≃ J') (v : I ⊕ J → M) (normal : M → N) :
    let e := Equiv.sumCongr eI eJ
    let cols : I' ⊕ J' → M := v ∘ e.symm
    (bM.reindex e).det cols /
      (bU.reindex eJ).det (fun j => normal (cols (Sum.inr j))) =
      bM.det v / bU.det (fun j => normal (v (Sum.inr j))) := by
  intro e cols
  have hm : (bM.reindex e).det cols = bM.det v :=
    (Module.Basis.det_reindex bM cols e).trans
      (congrArg (fun w => bM.det w) (funext fun j => congrArg v (e.symm_apply_apply j)))
  have hn : (bU.reindex eJ).det (fun j => normal (cols (Sum.inr j))) =
      bU.det (fun j => normal (v (Sum.inr j))) := by
    rw [Module.Basis.det_reindex bU (fun j => normal (cols (Sum.inr j))) eJ]
    apply congrArg (fun w => bU.det w)
    funext j
    change normal (v (e.symm (Sum.inr (eJ j)))) = normal (v (Sum.inr j))
    have he : e.symm (Sum.inr (eJ j)) = Sum.inr j := by
      apply e.injective
      rw [e.apply_symm_apply] <;> rfl
    rw [he]
  exact congrArg₂ (· / ·) hm hn

end LocalDensityMass.Manuscript.Section08
