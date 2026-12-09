import LocalDensityMass.Foundations.FiniteGroups.FiniteFixedSpaceCompactness
import LocalDensityMass.Foundations.Representations.TwoGroupFixedVectors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Fixed vectors for geometric matrix two-groups. The actor group need not
be defined over the finite ground field: only its faithful finite
matrix representation has coefficients in an algebraic extension. -/
noncomputable section
open Module
universe u
namespace LocalDensityMass.LinearTwoGroupFixedVectors
variable {k K G V : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [Group G]
  [AddCommGroup V] [Module K V] {n : ℕ}

/-- The whole subgroup whose forward AND inverse matrices have coefficients
in one intermediate field. No descent of the actor group is assumed. -/
def coefficientSubgroup (ι : G →* Matrix (Fin n) (Fin n) K)
    (E : IntermediateField k K) : Subgroup G where
  carrier := {g | (∀ i j, ι g i j ∈ E) ∧ (∀ i j, ι g⁻¹ i j ∈ E)}
  one_mem' := by
    constructor <;> intro i j <;> simp only [inv_one, map_one] <;>
      by_cases h : i = j <;> simp [Matrix.one_apply,h]
  mul_mem' := by
    intro g h hg hh
    constructor
    · intro i j
      rw [map_mul,Matrix.mul_apply]
      exact E.sum_mem (fun r _ => E.mul_mem (hg.1 i r) (hh.1 r j))
    · intro i j
      rw [mul_inv_rev,map_mul,Matrix.mul_apply]
      exact E.sum_mem (fun r _ => E.mul_mem (hh.2 i r) (hg.2 r j))
  inv_mem' := by
    intro g hg
    change (∀ i j, ι g⁻¹ i j ∈ E) ∧ (∀ i j, ι (g⁻¹)⁻¹ i j ∈ E)
    simpa only [inv_inv] using And.intro hg.2 hg.1

omit [CharP k 2] [Algebra.IsAlgebraic k K] in
/-- Coefficient matrices inject the entire coefficient subgroup into a
finite matrix set, without any finite-type/descent hypothesis on G. -/
theorem coefficientSubgroup_finite (ι : G →* Matrix (Fin n) (Fin n) K)
    (hi : Function.Injective ι) (E : IntermediateField k K) [FiniteDimensional k E] :
    Finite (coefficientSubgroup ι E) := by
  letI : Finite E := Module.finite_of_finite k
  let f : coefficientSubgroup ι E → Matrix (Fin n) (Fin n) E :=
    fun g i j => ⟨ι g.val i j,g.property.1 i j⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  apply hi
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun he i) j)

include k in
/-- Every finite family in an algebraic finite matrix two-group has an nonzero common fixed vector in any representation over the receiving field. -/
theorem finite_family_fixed [Nontrivial V]
    (ι : G →* Matrix (Fin n) (Fin n) K) (hi : Function.Injective ι)
    (ρ : G →* Module.End K V) (hG : IsPGroup 2 G) (s : Finset G) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ s, ρ g v = v := by
  classical
  let t : Finset K := s.biUnion (fun g => Finset.univ.biUnion
    (fun i => Finset.univ.biUnion (fun j => {ι g i j,ι g⁻¹ i j})))
  let E := IntermediateField.adjoin k (t : Set K)
  letI : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hs (g : G) (hg : g ∈ s) : g ∈ coefficientSubgroup ι E := by
    constructor <;> intro i j <;> apply IntermediateField.subset_adjoin <;>
      apply Finset.mem_biUnion.mpr ⟨g,hg,?_⟩ <;>
      apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩ <;>
      apply Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩ <;> simp
  letI : Finite (coefficientSubgroup ι E) := coefficientSubgroup_finite ι hi E
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have hE : IsPGroup 2 (coefficientSubgroup ι E) :=
    hG.of_injective (coefficientSubgroup ι E).subtype Subtype.val_injective
  obtain ⟨v,hv,hfix⟩ := TwoGroupFixedVectors.finite_group_fixed
    (ρ.comp (coefficientSubgroup ι E).subtype) hE
  exact ⟨v,hv,fun g hg => hfix ⟨g,hs g hg⟩⟩

include k in
/-- Every nonzero finite-dimensional representation of the entire geometric matrix two-group has a nonzero common fixed vector. -/
theorem common_fixed [Module.Finite K V] [Nontrivial V]
    (ι : G →* Matrix (Fin n) (Fin n) K) (hi : Function.Injective ι)
    (ρ : G →* Module.End K V) (hG : IsPGroup 2 G) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v :=
  TwoGroupFixedVectors.fixed_of_finite_fixed ρ (finite_family_fixed (k := k) ι hi ρ hG)
end LocalDensityMass.LinearTwoGroupFixedVectors
