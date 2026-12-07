import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingWordCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingGroup
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped BigOperators TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingPrimitiveRecovery
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingSpanning
  FrobeniusEnvelopingWordCoordinates
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)
local instance : DecidableEq I := Classical.decEq I

/-- The canonical coproduct, with every partition of the finite word. -/
theorem delta_word (s : Finset I) :
    FrobeniusEnvelopingGroup.delta k M F (basisWord F b s) =
      ∑ t ∈ s.powerset, basisWord F b (s \ t) ⊗ₜ[k] basisWord F b t := by
  classical
  simp only [basisWord,map_prod,FrobeniusEnvelopingGroup.delta_generator]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  have hl : (∏ i ∈ t, (1 : Coordinate k M F) ⊗ₜ[k] generator k M F (b i)) =
      1 ⊗ₜ[k] (∏ i ∈ t, generator k M F (b i)) := by
    change (∏ i ∈ t, (Algebra.TensorProduct.includeRight : Coordinate k M F →ₐ[k]
      Coordinate k M F ⊗[k] Coordinate k M F) (generator k M F (b i))) =
      (Algebra.TensorProduct.includeRight : Coordinate k M F →ₐ[k]
        Coordinate k M F ⊗[k] Coordinate k M F) (∏ i ∈ t, generator k M F (b i))
    rw [map_prod]
  have hr : (∏ i ∈ s \ t, generator k M F (b i) ⊗ₜ[k] (1 : Coordinate k M F)) =
      (∏ i ∈ s \ t, generator k M F (b i)) ⊗ₜ[k] 1 := by
    change (∏ i ∈ s \ t, (Algebra.TensorProduct.includeLeft : Coordinate k M F →ₐ[k]
      Coordinate k M F ⊗[k] Coordinate k M F) (generator k M F (b i))) =
      (Algebra.TensorProduct.includeLeft : Coordinate k M F →ₐ[k]
        Coordinate k M F ⊗[k] Coordinate k M F) (∏ i ∈ s \ t, generator k M F (b i))
    rw [map_prod]
  rw [hl,hr,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

include hF in
theorem tensorCoefficient_delta_word (a c s : Finset I) :
    tensorCoefficient F hF b a c (FrobeniusEnvelopingGroup.delta k M F (basisWord F b s)) =
      if c ⊆ s then (if s \ c = a then 1 else 0) else 0 := by
  classical
  rw [delta_word]
  simp only [map_sum,tensorCoefficient_tmul,coefficient_word]
  simp [Finset.sum_ite_eq',Finset.mem_powerset]

include hF in
/-- Detection on the whole tensor; disjoint possibly empty words are kept. -/
theorem tensorCoefficient_delta (a c : Finset I) (hac : Disjoint a c)
    (x : Coordinate k M F) :
    tensorCoefficient F hF b a c (FrobeniusEnvelopingGroup.delta k M F x) =
      coefficient F hF b (a ∪ c) x := by
  classical
  have hmap : (tensorCoefficient F hF b a c).comp
      (FrobeniusEnvelopingGroup.delta k M F).toLinearMap = coefficient F hF b (a ∪ c) := by
    apply (wordBasis F hF b).ext
    intro s
    rw [wordBasis_apply]
    change tensorCoefficient F hF b a c (FrobeniusEnvelopingGroup.delta k M F (basisWord F b s)) = _
    rw [tensorCoefficient_delta_word,coefficient_word]
    by_cases hs : s = a ∪ c
    · subst s
      simp [Finset.union_sdiff_cancel_right hac]
    · by_cases hc : c ⊆ s
      · have hn : s \ c ≠ a := by
          intro he
          have hu := Finset.sdiff_union_of_subset hc
          rw [he] at hu
          exact hs hu.symm
        simp [hc,hn,hs]
      · simp [hc,hs]
  exact congrArg (fun f : Coordinate k M F →ₗ[k] k => f x) hmap

include hF in
theorem primitive_coefficient_union (a c : Finset I) (hac : Disjoint a c)
    (ha : a.Nonempty) (hc : c.Nonempty) (x : Coordinate k M F)
    (hx : FrobeniusEnvelopingGroup.delta k M F x = 1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) :
    coefficient F hF b (a ∪ c) x = 0 := by
  classical
  rw [← tensorCoefficient_delta F hF b a c hac x,hx,map_add,
    tensorCoefficient_tmul,tensorCoefficient_tmul,coefficient_one,coefficient_one]
  simp [ha.ne_empty,hc.ne_empty]

include hF in
theorem primitive_coefficient_empty (x : Coordinate k M F)
    (hx : FrobeniusEnvelopingGroup.delta k M F x = 1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) :
    coefficient F hF b ∅ x = 0 := by
  have h := congrArg (tensorCoefficient F hF b ∅ ∅) hx
  rw [tensorCoefficient_delta F hF b ∅ ∅ (by simp),Finset.empty_union,map_add,
    tensorCoefficient_tmul,tensorCoefficient_tmul,coefficient_one] at h
  simp only [ite_true,one_mul,mul_one] at h
  exact add_eq_left.mp h.symm

include hF in
/-- Milne14.43 primitive recovery for the same abelian restricted
 enveloping algebra. No coproduct/basis/recovery certificate is an input. -/
theorem exists_generator_of_primitive (x : Coordinate k M F)
    (hx : FrobeniusEnvelopingGroup.delta k M F x = 1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) :
    ∃ m : M, generator k M F m = x := by
  classical
  let b := Module.Free.chooseBasis k M
  have hm : x ∈ LinearMap.range (generator k M F) := by
    rw [← (wordBasis F hF b).linearCombination_repr x,
      Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro s hs
    have hc : (wordBasis F hF b).repr x s = coefficient F hF b s x := rfl
    rw [hc,wordBasis_apply]
    by_cases hz : coefficient F hF b s x = 0
    · rw [hz,zero_smul]; exact Submodule.zero_mem _
    by_cases he : s = ∅
    · subst s
      exact False.elim (hz (primitive_coefficient_empty F hF b x hx))
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    by_cases hr : (s.erase i).Nonempty
    · have hzero := primitive_coefficient_union F hF b {i} (s.erase i)
        (by simp) (by simp) hr x hx
      have hu : {i} ∪ s.erase i = s := by simpa using Finset.insert_erase hi
      rw [hu] at hzero
      exact False.elim (hz hzero)
    · have hrem : s.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
      have hsingle : s = {i} := by rw [← Finset.insert_erase hi,hrem]; simp
      rw [hsingle,basisWord,Finset.prod_singleton]
      exact ⟨coefficient F hF b {i} x • b i,by rw [map_smul]⟩
  exact hm

end LocalDensityMass.FrobeniusEnvelopingPrimitiveRecovery
