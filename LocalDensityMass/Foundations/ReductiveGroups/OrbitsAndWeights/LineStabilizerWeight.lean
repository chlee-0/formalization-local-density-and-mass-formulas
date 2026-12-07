import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.Coalgebra.Comodule.Dual
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector

/-! # The character of a line preserved by a whole subgroup

Containment in a whole line stabilizer makes the quotient coefficients
against functionals vanishing on the line zero. The quotient coaction
therefore takes a nonzero generator to its line tensored with the
quotient, which determines a unique group-like weight.
-/

noncomputable section

open TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LineStabilizerWeight

/-- A subgroup contained in the whole stabilizer of a nonzero vector line
acts on its generator through a unique character of the same quotient. -/
theorem existsUnique_weight_of_stabilizer_le
    {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Comodule k H V] (J : HopfIdeal k H)
    (v : V) (hv : v ≠ 0) (hJ : (k ∙ v).stabilizerHopfIdeal H ≤ J) :
    ∃! χ : GroupLike k (H ⧸ J.toIdeal), v ∈ J.weightSpace V χ := by
  let W := k ∙ v
  let q := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  letI : Comodule k (H ⧸ J.toIdeal) V := Comodule.Corestrict q.toCoalgHom
  have hmem : v ∈ W := Submodule.mem_span_singleton_self v
  have hcoeff := (Submodule.stabilizerHopfIdeal_le_iff (H := H) W J).mp hJ
  have hrange :
      Comodule.coact (R := k) (C := H ⧸ J.toIdeal) v ∈
        LinearMap.range (TensorProduct.map W.subtype
          (LinearMap.id : (H ⧸ J.toIdeal) →ₗ[k] (H ⧸ J.toIdeal))) := by
    apply (Submodule.coact_mem_range_iff_forall_matrixCoefficient_eq_zero W v).mpr
    intro ψ
    have hcore : Comodule.matrixCoefficient (C := H ⧸ J.toIdeal) (ψ ∘ₗ W.mkQ) v =
        q (Comodule.matrixCoefficient (C := H) (ψ ∘ₗ W.mkQ) v) :=
      CoalgHom.matrixCoefficient_corestrict q.toCoalgHom (ψ ∘ₗ W.mkQ) v
    rw [hcore]
    change Ideal.Quotient.mk J.toIdeal
      (Comodule.matrixCoefficient (C := H) (ψ ∘ₗ W.mkQ) v) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr (hcoeff ψ v hmem))
  obtain ⟨c, hc, hcoact⟩ :=
    Comodule.exists_isGroupLikeElem_coact_eq_tmul_of_mem_range hv hrange
  refine ⟨⟨c, hc⟩, HopfIdeal.mem_weightSpace.mpr hcoact, ?_⟩
  intro χ hχ
  have hχ' : Comodule.coact (R := k) (C := H ⧸ J.toIdeal) v = v ⊗ₜ[k] χ.val :=
    HopfIdeal.mem_weightSpace.mp hχ
  apply GroupLike.val_injective
  exact Comodule.eq_of_coact_eq_tmul hv hχ' hcoact

section Dual

attribute [local instance] TauCeti.Comodule.dual

/-- The unique weight theorem for the dual comodule and its whole
covector-line stabilizer supplies the weight of a chart coordinate. -/
theorem existsUnique_dual_weight_of_stabilizer_le
    {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V]
    (J : HopfIdeal k H) (φ : Module.Dual k V) (hφ : φ ≠ 0)
    (hJ : (k ∙ φ).stabilizerHopfIdeal H ≤ J) :
    ∃! χ : GroupLike k (H ⧸ J.toIdeal), φ ∈ J.weightSpace (Module.Dual k V) χ :=
  existsUnique_weight_of_stabilizer_le J φ hφ hJ

end Dual

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LineStabilizerWeight
