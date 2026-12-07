import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticQuotient
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! Residual parity without assuming polar nondegeneracy.
The alternating-form proofs use the standard
field, finite-dimensionality and nondegeneracy or complement
hypotheses. -/
noncomputable section
namespace LocalDensityMass.Alternating
open Module Submodule
theorem even_finrank
    {FieldType Space : Type*} [Field FieldType] [AddCommGroup Space] [Module FieldType Space]
    [FiniteDimensional FieldType Space] {form : LinearMap.BilinForm FieldType Space}
    (hAlt : form.IsAlt) (hNondegenerate : form.Nondegenerate) :
    Even (finrank FieldType Space) := by
  by_cases finrank_ne_zero : finrank FieldType Space = 0
  · rw [finrank_ne_zero]
    exact Even.zero
  obtain ⟨first, first_ne_zero⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (Nat.pos_of_ne_zero finrank_ne_zero)
  obtain ⟨second, pairing_ne_zero⟩ : ∃ second, form first second ≠ 0 := by
    by_contra pairingZero
    push_neg at pairingZero
    exact first_ne_zero (hNondegenerate.1 first pairingZero)
  have reverse_pairing_ne_zero : form second first ≠ 0 := by
    rw [← hAlt.neg_eq first second]
    exact neg_ne_zero.mpr pairing_ne_zero
  have pair_independent : LinearIndependent FieldType ![first, second] := by
    rw [LinearIndependent.pair_iff]
    intro leftCoeff rightCoeff combination_eq
    have right_mul_zero : rightCoeff * form first second = 0 := by
      have pairingZero := congrArg (form first) combination_eq
      simpa [hAlt.self_eq_zero] using pairingZero
    have right_eq_zero : rightCoeff = 0 := (mul_eq_zero.mp right_mul_zero).resolve_right pairing_ne_zero
    have left_smul_zero : leftCoeff • first = 0 := by
      simpa [right_eq_zero] using combination_eq
    have left_eq_zero : leftCoeff = 0 := (smul_eq_zero.mp left_smul_zero).resolve_right first_ne_zero
    exact ⟨left_eq_zero, right_eq_zero⟩
  let plane : Submodule FieldType Space := span FieldType ({first, second} : Set Space)
  have plane_finrank : finrank FieldType plane = 2 := by
    have span_finrank := finrank_span_eq_card pair_independent
    rw [Matrix.range_cons_cons_empty] at span_finrank
    exact span_finrank
  have first_mem : first ∈ plane := by
    exact subset_span (by simp)
  have second_mem : second ∈ plane := by
    exact subset_span (by simp)
  have plane_disjoint : Disjoint plane (form.orthogonal plane) := by
    rw [disjoint_iff_inf_le]
    intro vector vector_mem
    have vector_mem_span : vector ∈ span FieldType ({first, second} : Set Space) := vector_mem.1
    rcases mem_span_pair.mp vector_mem_span with ⟨leftCoeff, rightCoeff, combination_eq⟩
    have first_pairing_zero : form first vector = 0 := vector_mem.2 first first_mem
    have second_pairing_zero : form second vector = 0 := vector_mem.2 second second_mem
    rw [← combination_eq] at first_pairing_zero second_pairing_zero
    have right_eq_zero : rightCoeff = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right pairing_ne_zero
      simpa [hAlt.self_eq_zero] using first_pairing_zero
    have left_eq_zero : leftCoeff = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right reverse_pairing_ne_zero
      simpa [hAlt.self_eq_zero] using second_pairing_zero
    simp [← combination_eq, left_eq_zero, right_eq_zero]
  have plane_nondegenerate : (form.restrict plane).Nondegenerate :=
    form.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl plane_disjoint
  let complement : Submodule FieldType Space := form.orthogonal plane
  have isComplement : IsCompl plane complement :=
    form.isCompl_orthogonal_of_restrict_nondegenerate
      hAlt.isRefl plane_nondegenerate
  have complement_alternating : (form.restrict complement).IsAlt := by
    intro vector
    exact hAlt.self_eq_zero vector.1
  have complement_nondegenerate : (form.restrict complement).Nondegenerate := by
    apply form.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl
    have double_orthogonal : form.orthogonal complement = plane := by
      exact form.orthogonal_orthogonal hNondegenerate hAlt.isRefl plane
    rw [double_orthogonal]
    exact isComplement.disjoint.symm
  have complement_finrank_lt : finrank FieldType complement < finrank FieldType Space := by
    have finrank_sum := Submodule.finrank_add_eq_of_isCompl isComplement
    rw [plane_finrank] at finrank_sum
    omega
  have complement_even := even_finrank complement_alternating complement_nondegenerate
  rcases complement_even with ⟨halfDimension, complement_finrank⟩
  refine ⟨halfDimension + 1, ?_⟩
  have finrank_sum := Submodule.finrank_add_eq_of_isCompl isComplement
  rw [plane_finrank, complement_finrank] at finrank_sum
  omega
termination_by finrank FieldType Space

/-- Any finite-dimensional complement to the kernel of an alternating bilinear form has even
dimension. The ambient space need not be finite-dimensional. -/
theorem even_finrank_of_isCompl_ker
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsAlt)
    {W : Submodule K V} [FiniteDimensional K W]
    (hW : IsCompl W (LinearMap.ker B)) : Even (finrank K W) := by
  have hAlt : (B.restrict W).IsAlt := fun x => hB x.1
  apply even_finrank hAlt
  apply hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  rw [LinearMap.separatingLeft_iff_ker_eq_bot,
    LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hW.codisjoint]
  · exact Submodule.disjoint_iff_comap_eq_bot.mp hW.disjoint
  · intro x _ y hy
    exact hB.isRefl.eq_zero (LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x)

end LocalDensityMass.Alternating

namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (Q : QuadraticForm K V)

/-- The polar kernel is separate from the simultaneous quadratic radical. -/
def polarRadical : Submodule K V := LinearMap.ker Q.polarBilin

omit [Finite K] [FiniteDimensional K V] in
theorem polar_isAlt : Q.polarBilin.IsAlt := by
  intro x
  change QuadraticMap.polar Q x x = 0
  rw [QuadraticMap.polar_self]
  rw [nsmul_eq_mul]
  change (2 : K) * Q x = 0
  have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [ht, zero_mul]

omit [Finite K] [CharP K 2] [FiniteDimensional K V] in
/-- On the polar radical, zero Q is exactly membership of the quadratic radical. -/
theorem polarRadical_zero_iff (hQ : radical Q = ⊥) (x : (polarRadical Q)) :
    Q x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hm : (x : V) ∈ radical Q := ⟨hx,fun y => LinearMap.congr_fun x.property y⟩
    rw [hQ] at hm
    exact Subtype.ext hm
  · rintro rfl; simp

/-- Finite characteristic-two residue supplies the square root needed only
inside the polar kernel. No local-field square root or defect converse is used. -/
theorem polarRadical_finrank_le_one (hQ : radical Q = ⊥) :
    Module.finrank K (polarRadical Q) ≤ 1 := by
  classical
  apply finrank_le_one_iff.mpr
  by_cases hn : ∃ x : (polarRadical Q), x ≠ 0
  · obtain ⟨x,hx⟩ := hn
    have hqx : Q x ≠ 0 := fun h => hx ((polarRadical_zero_iff Q hQ x).mp h)
    refine ⟨x,fun y => ?_⟩
    obtain ⟨t,ht⟩ := isSquare_of_charTwo' (Q y / Q x)
    have hmul : t^2*Q x = Q y := ((div_eq_iff hqx).mp (by simpa [pow_two] using ht)).symm
    have hzero : Q ((y-t • x : (polarRadical Q)) : V) = 0 := by
      simp only [Submodule.coe_sub, Submodule.coe_smul]
      rw [sub_eq_add_neg]
      rw [QuadraticMap.map_add Q, Q.map_neg, Q.map_smul]
      have hp : QuadraticMap.polar Q (y : V) (-(t • (x : V))) = 0 :=
        LinearMap.congr_fun y.property _
      rw [hp]
      change Q y + (t*t)*Q x + 0 = 0
      rw [← pow_two, hmul]
      have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
      rw [add_zero, ← two_mul, ht, zero_mul]
    have heq := (polarRadical_zero_iff Q hQ (y-t • x)).mp hzero
    exact ⟨t,(sub_eq_zero.mp heq).symm⟩
  · push_neg at hn
    exact ⟨0,fun y => ⟨0,by simp [hn y]⟩⟩

/-- Odd dimension is equivalent to a nonzero quadratic value in the polar
radical, for a finite-field form with zero quadratic radical. -/
theorem odd_finrank_iff_polar_witness (hQ : radical Q = ⊥) :
    Odd (Module.finrank K V) ↔
      ∃ x : V, Q x ≠ 0 ∧ ∀ y, QuadraticMap.polar Q x y = 0 := by
  classical
  obtain ⟨W,hW⟩ := (polarRadical Q).exists_isCompl
  have heven : Even (Module.finrank K W) :=
    Alternating.even_finrank_of_isCompl_ker (polar_isAlt Q) hW.symm
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  have hle := polarRadical_finrank_le_one Q hQ
  rcases heven with ⟨d,hd⟩
  constructor
  · rintro ⟨m,hm⟩
    have hpos : 0 < Module.finrank K (polarRadical Q) := by omega
    obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨x,fun h => hx ((polarRadical_zero_iff Q hQ x).mp h),
      fun y => LinearMap.congr_fun x.property y⟩
  · rintro ⟨x,hx,hpol⟩
    have hm : x ∈ (polarRadical Q) := LinearMap.mem_ker.mpr (LinearMap.ext hpol)
    have hx0 : (⟨x,hm⟩ : (polarRadical Q)) ≠ 0 := by
      intro hz
      have hz' : x = 0 := congrArg Subtype.val hz
      exact hx (hz' ▸ Q.map_zero)
    have hpos : 0 < Module.finrank K (polarRadical Q) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hm⟩,hx0⟩
    refine ⟨d,?_⟩
    omega

end LocalDensityMass.Quadratic
