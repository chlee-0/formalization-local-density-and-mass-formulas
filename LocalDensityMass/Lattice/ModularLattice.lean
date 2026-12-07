import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport
import LocalDensityMass.Lattice.OrthogonalSums
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Fraction-field duals and scaled unimodular Gram presentations.
A presentation proves modularity; existence of modular Jordan splittings is
not assumed by the dual definition or constructed by this module. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- Coefficientwise embedding of the integral coordinate lattice. -/
def integralEmbedding (_L : BasedLattice A F n) : (Fin n → A) →ₗ[A] (Fin n → F) where
  toFun x j := algebraMap A F (x j)
  map_add' x y := by ext j; exact map_add _ _ _
  map_smul' a x := by ext j; simp [Algebra.smul_def]

/-- The integral lattice as an A-submodule of its generic fiber. -/
def embeddedLattice : Submodule A (Fin n → F) := LinearMap.range L.integralEmbedding

theorem mem_embeddedLattice (x : Fin n → F) :
    x ∈ L.embeddedLattice ↔ ∃ y : Fin n → A, (fun j => algebraMap A F (y j)) = x := Iff.rfl

/-- The generic bilinear h, without the factor 2 of its polar. -/
def genericPairing : LinearMap.BilinForm F (Fin n → F) :=
  (L.gram.map (algebraMap A F)).toBilin'

theorem genericPairing_symmetric : L.genericPairing.IsSymm := by
  apply matrix_bilin_symmetric
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg (algebraMap A F) (L.gram_symmetric.apply i j)

/-- The source dual {x in F^n : h(x,L) is integral}. -/
def dualLattice : Submodule A (Fin n → F) :=
  L.genericPairing.dualSubmodule L.embeddedLattice

theorem mem_dualLattice (x : Fin n → F) :
    x ∈ L.dualLattice ↔ ∀ y : Fin n → A,
      L.genericPairing x (fun j => algebraMap A F (y j)) ∈ (1 : Submodule A F) := by
  constructor
  · intro hx y
    exact hx _ ((L.mem_embeddedLattice _).mpr ⟨y,rfl⟩)
  · intro hx y hy
    obtain ⟨z,rfl⟩ := (L.mem_embeddedLattice y).mp hy
    exact hx z

theorem genericPairing_single (x : Fin n → F) (j : Fin n) :
    L.genericPairing x (Pi.single j 1) = (L.gram.map (algebraMap A F) *ᵥ x) j := by
  rw [L.genericPairing_symmetric.eq x (Pi.single j 1)]
  simp only [genericPairing, Matrix.toBilin'_apply', single_dotProduct, one_mul]

/-- Dual membership is the coordinatewise integrality of Hx. -/
theorem mem_dualLattice_iff_mulVec (x : Fin n → F) :
    x ∈ L.dualLattice ↔ (L.gram.map (algebraMap A F) *ᵥ x) ∈ L.embeddedLattice := by
  rw [L.mem_dualLattice, L.mem_embeddedLattice]
  constructor
  · intro hx
    have he : ∀ j, ∃ a : A, algebraMap A F a = (L.gram.map (algebraMap A F) *ᵥ x) j := by
      intro j
      have h := hx (Pi.single j 1)
      have hsingle : (fun k => algebraMap A F ((Pi.single j (1 : A) : Fin n → A) k)) = (Pi.single j (1 : F) : Fin n → F) := by
        ext k; by_cases hk : k=j <;> simp [Pi.single_apply,hk]
      rw [hsingle,L.genericPairing_single] at h
      exact (Submodule.mem_one.mp h)
    choose y hy using he
    exact ⟨y,funext hy⟩
  · rintro ⟨y,hy⟩ z
    have he : L.genericPairing x (fun j => algebraMap A F (z j)) =
        algebraMap A F (dotProduct z y) := by
      rw [L.genericPairing_symmetric.eq, genericPairing, Matrix.toBilin'_apply', ← hy]
      simp only [dotProduct,map_sum,map_mul]
    rw [he]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩

/-- Integral matrix multiplication preserves the integral lattice. -/
theorem mapped_mulVec_mem (M : Matrix (Fin n) (Fin n) A) {x : Fin n → F}
    (hx : x ∈ L.embeddedLattice) : M.map (algebraMap A F) *ᵥ x ∈ L.embeddedLattice := by
  obtain ⟨y,rfl⟩ := (L.mem_embeddedLattice x).mp hx
  apply (L.mem_embeddedLattice _).mpr
  refine ⟨M *ᵥ y, ?_⟩
  ext j
  exact RingHom.map_mulVec (algebraMap A F) M y j

/-- Fractional scalar image of the integral lattice in F^n. -/
def fractionalEmbedding (_L : BasedLattice A F n) (c : F) :
    (Fin n → A) →ₗ[A] (Fin n → F) where
  toFun y j := c * algebraMap A F (y j)
  map_add' y z := by ext j; simp [mul_add]
  map_smul' a y := by ext j; simp [Algebra.smul_def]; ring

def scaledEmbeddedLattice (c : F) : Submodule A (Fin n → F) :=
  LinearMap.range (L.fractionalEmbedding c)

theorem mem_scaledEmbeddedLattice (c : F) (x : Fin n → F) :
    x ∈ L.scaledEmbeddedLattice c ↔
      ∃ y : Fin n → A, x = c • (fun j => algebraMap A F (y j)) := by
  change (∃ y : Fin n → A, (fun j => c * algebraMap A F (y j)) = x) ↔ _
  simp only [eq_comm,Pi.smul_def,smul_eq_mul]

/-- Source modularity, stated using the dual and a field scalar image. -/
def IsModular (π : A) (s : ℕ) : Prop :=
  L.dualLattice = L.scaledEmbeddedLattice ((algebraMap A F π)^(-(s : ℤ)))

/-- Matrix data realizing H=π^s U with an integral inverse of U.
No modularity, filtration or support conclusion is stored as a field. -/
structure ScaledUnimodularGram (π : A) (s : ℕ) where
  primitive : Matrix (Fin n) (Fin n) A
  inverse : Matrix (Fin n) (Fin n) A
  factorization : L.gram = π^s • primitive
  inverse_mul : inverse * primitive = 1

namespace ScaledUnimodularGram
variable {L} {π : A} {s : ℕ}

/-- A unit primitive matrix supplies the integral inverse, rather than asking for it. -/
def ofFactorization (U : Matrix (Fin n) (Fin n) A) (hU : IsUnit U)
    (hH : L.gram = π^s • U) : L.ScaledUnimodularGram π s where
  primitive := U
  inverse := (hU.unit⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ)
  factorization := hH
  inverse_mul := hU.val_inv_mul

/-- A unit determinant suffices for the primitive presentation. -/
def ofDetFactorization (U : Matrix (Fin n) (Fin n) A) (hU : IsUnit U.det)
    (hH : L.gram = π^s • U) : L.ScaledUnimodularGram π s :=
  ofFactorization U ((Matrix.isUnit_iff_isUnit_det U).mpr hU) hH

variable (P : L.ScaledUnimodularGram π s)
include P

/-- The primitive inverse clears the denominators of the Gram inverse. -/
def gramScaleBound : L.GramScaleBound π s where
  numerator := P.inverse
  left_inverse := by rw [P.factorization, Matrix.mul_smul, P.inverse_mul]

/-- Exact pairing divisibility at the modular scale. -/
theorem pairing_divisible (x y : Fin n → A) : π^s ∣ L.h x y := by
  rw [h,P.factorization,map_smul]
  change π^s ∣ (π^s • P.primitive.toBilin') x y
  change π^s ∣ π^s * P.primitive.toBilin' x y
  exact dvd_mul_right _ _

/-- Below the modular scale, all integral vectors satisfy the pairing condition. -/
theorem pairingLattice_eq_top {i : ℕ} (hi : i ≤ s) : L.pairingLattice π i = ⊤ := by
  apply top_unique
  intro x _ y
  exact (pow_dvd_pow π hi).trans (P.pairing_divisible x y)

/-- The complete pairing filtration for a scaled unimodular block. -/
theorem pairingLattice_mem (hπ : π ≠ 0) (i : ℕ) (x : Fin n → A) :
    x ∈ L.pairingLattice π i ↔ ∃ y, x = π^(i-s) • y := by
  constructor
  · intro hx
    by_cases hi : s ≤ i
    · exact L.pairing_scalar_of_bound hπ P.gramScaleBound hi x hx
    · exact ⟨x,by simp [Nat.sub_eq_zero_of_le (by omega : i ≤ s)]⟩
  · rintro ⟨y,rfl⟩ z
    have h := P.pairing_divisible y z
    rw [LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul]
    by_cases hi : s ≤ i
    · have he : π^i = π^(i-s)*π^s := by rw [← pow_add,Nat.sub_add_cancel hi]
      rw [he]
      exact mul_dvd_mul_left _ h
    · exact (pow_dvd_pow π (by omega : i ≤ s)).trans (by simpa [Nat.sub_eq_zero_of_le (by omega : i ≤ s)] using h)

/-- Source A_i formula on a modular block, as an equality of submodules. -/
theorem pairingLattice_eq_scalar (hπ : π ≠ 0) (i : ℕ) :
    L.pairingLattice π i = L.scalarLattice ⊤ (π^(i-s)) := by
  ext x
  rw [P.pairingLattice_mem hπ, L.mem_scalarLattice]
  simp only [Submodule.mem_top, true_and,eq_comm]

/-- The block's scale ideal is exactly its modular scale. -/
theorem scaleIdeal_eq : L.scaleIdeal ⊤ = Ideal.span {π^s} := by
  apply le_antisymm
  · have h := L.pairingLattice_scaleIdeal_le π s
    rwa [P.pairingLattice_eq_top (le_refl s)] at h
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    let j : Fin n := ⟨0,L.rank_pos⟩
    have he := congrFun (congrFun P.gramScaleBound.left_inverse j) j
    have hm : (P.inverse * L.gram) j j ∈ L.scaleIdeal ⊤ := by
      rw [Matrix.mul_apply]
      apply Ideal.sum_mem
      intro k _
      apply Ideal.mul_mem_left
      have h := L.pairing_mem_scaleIdeal ⊤
        ⟨Pi.single k 1,Submodule.mem_top⟩ ⟨Pi.single j 1,Submodule.mem_top⟩
      simpa only [BasedLattice.h,Matrix.toBilin'_apply',Matrix.mulVec_single_one,single_dotProduct,
        one_mul, Matrix.col_apply] using h
    have he' : (P.inverse * L.gram) j j = π^s := by
      simpa [gramScaleBound,Pi.smul_apply,smul_eq_mul] using he
    rw [he'] at hm
    exact hm

/-- The integral primitive inverse gives the generic scaled inverse identity. -/
theorem generic_inverse_mul :
    P.inverse.map (algebraMap A F) * L.gram.map (algebraMap A F) =
      (algebraMap A F π)^s • (1 : Matrix (Fin n) (Fin n) F) := by
  ext i j
  have he := congrArg (algebraMap A F)
    (congrFun (congrFun P.gramScaleBound.left_inverse i) j)
  by_cases hij : i=j <;>
    simpa [gramScaleBound,Matrix.mul_apply,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,Matrix.one_apply,hij] using he

/-- Generic dual membership becomes integrality after multiplying by π^s. -/
theorem dualLattice_mem (x : Fin n → F) :
    x ∈ L.dualLattice ↔ (algebraMap A F π)^s • x ∈ L.embeddedLattice := by
  rw [L.mem_dualLattice_iff_mulVec]
  constructor
  · intro hx
    have hm := L.mapped_mulVec_mem P.inverse hx
    rw [Matrix.mulVec_mulVec,P.generic_inverse_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at hm
    exact hm
  · intro hx
    have hm := L.mapped_mulVec_mem P.primitive hx
    have he : L.gram.map (algebraMap A F) =
        (algebraMap A F π)^s • P.primitive.map (algebraMap A F) := by
      ext i j
      simpa [Matrix.map_apply,Pi.smul_apply,smul_eq_mul] using
        congrArg (algebraMap A F) (congrFun (congrFun P.factorization i) j)
    rw [he,Matrix.smul_mulVec]
    simpa only [Matrix.mulVec_smul] using hm

/-- A scaled unimodular presentation proves source dual-lattice modularity. -/
theorem isModular (hπ : π ≠ 0) : L.IsModular π s := by
  have hπF : algebraMap A F π ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne hπ
  unfold IsModular
  ext x
  rw [P.dualLattice_mem, L.mem_embeddedLattice, L.mem_scaledEmbeddedLattice]
  have he : (algebraMap A F π)^(-(s : ℤ)) = ((algebraMap A F π)^s)⁻¹ := by
    rw [zpow_neg,zpow_natCast]
  rw [he]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y, ?_⟩
    rw [hy,smul_smul,inv_mul_cancel₀ (pow_ne_zero s hπF),one_smul]
  · rintro ⟨y,rfl⟩
    exact ⟨y,by rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero s hπF),one_smul]⟩

/-- Exact scale of every A_i in the single modular block filtration. -/
theorem pairingLattice_scaleIdeal (hπ : π ≠ 0) (i : ℕ) :
    L.scaleIdeal (L.pairingLattice π i) = Ideal.span {π^(2*(i-s)+s)} := by
  rw [P.pairingLattice_eq_scalar hπ, L.scaleIdeal_scalarLattice, P.scaleIdeal_eq,
    Ideal.span_singleton_mul_span_singleton, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm (i-s) 2]

theorem occurring_scaleIdeal : L.scaleIdeal (L.pairingLattice π s) = Ideal.span {π^s} := by
  rw [P.pairingLattice_eq_top (le_refl s), P.scaleIdeal_eq]

end ScaledUnimodularGram

namespace IsModular
variable {L} {π : A} {s : ℕ} (hM : L.IsModular π s)
include hM

/-- Source modularity is equivalent to integrality after multiplying by π^s. -/
theorem dual_mem (hπ : π ≠ 0) (x : Fin n → F) :
    x ∈ L.dualLattice ↔ (algebraMap A F π)^s • x ∈ L.embeddedLattice := by
  have hp : algebraMap A F π ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne hπ
  rw [hM, L.mem_scaledEmbeddedLattice, L.mem_embeddedLattice]
  rw [zpow_neg, zpow_natCast]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,by rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero s hp),one_smul]⟩
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    rw [hy,smul_smul,inv_mul_cancel₀ (pow_ne_zero s hp),one_smul]

/-- Modularity itself forces an integral primitive Gram factorization. -/
theorem exists_factorization (hπ : π ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) A, L.gram = π^s • U := by
  classical
  have hp : algebraMap A F π ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne hπ
  have hc : ∀ j : Fin n, ∃ y : Fin n → A,
      (fun i => algebraMap A F (y i)) =
        L.gram.map (algebraMap A F) *ᵥ
          (((algebraMap A F π)^s)⁻¹ • (Pi.single j 1 : Fin n → F)) := by
    intro j
    apply (L.mem_embeddedLattice _).mp
    apply (L.mem_dualLattice_iff_mulVec _).mp
    rw [hM, L.mem_scaledEmbeddedLattice, zpow_neg, zpow_natCast]
    refine ⟨Pi.single j 1,?_⟩
    congr 1
    ext i
    by_cases hi : i=j <;> simp [Pi.single_apply,hi]
  choose cols hcols using hc
  refine ⟨fun i j => cols j i,?_⟩
  ext i j
  apply IsFractionRing.injective A F
  change algebraMap A F (L.gram i j) = algebraMap A F (π^s * cols j i)
  simp only [map_mul, map_pow]
  have he := congrFun (hcols j) i
  simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, Matrix.map_apply] at he
  have he' := congrArg (fun t : F => (algebraMap A F π)^s * t) he
  simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero s hp), one_mul] using he'.symm

/-- A primitive factor coming from a modular lattice is unimodular over A. -/
theorem factor_isUnit (hπ : π ≠ 0) (U : Matrix (Fin n) (Fin n) A)
    (hH : L.gram = π^s • U) : IsUnit U := by
  have hp : algebraMap A F π ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne hπ
  have hHF : L.gram.map (algebraMap A F) =
      (algebraMap A F π)^s • U.map (algebraMap A F) := by
    ext i j
    simpa [Matrix.map_apply,Pi.smul_apply,smul_eq_mul] using
      congrArg (algebraMap A F) (congrFun (congrFun hH i) j)
  have hg : IsUnit (L.gram.map (algebraMap A F)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero)
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hg
    (fun j => algebraMap A F (y j))
  have hd : x ∈ L.dualLattice := by
    rw [L.mem_dualLattice_iff_mulVec, hx]
    exact (L.mem_embeddedLattice _).mpr ⟨y,rfl⟩
  rw [hM,L.mem_scaledEmbeddedLattice,zpow_neg,zpow_natCast] at hd
  obtain ⟨z,rfl⟩ := hd
  rw [hHF,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero s hp),one_smul] at hx
  refine ⟨z,?_⟩
  ext j
  apply IsFractionRing.injective A F
  rw [RingHom.map_mulVec]
  exact congrFun hx j

/-- Construct the supplied presentation directly from equality with the dual lattice. -/
def presentation (hπ : π ≠ 0) : L.ScaledUnimodularGram π s :=
  ScaledUnimodularGram.ofFactorization
    (hM.exists_factorization hπ).choose
    (hM.factor_isUnit hπ _ (hM.exists_factorization hπ).choose_spec)
    (hM.exists_factorization hπ).choose_spec

/-- The inverse-Gram bound is derived from modularity, not supplied separately. -/
def gramScaleBound (hπ : π ≠ 0) : L.GramScaleBound π s :=
  (hM.presentation hπ).gramScaleBound

/-- Source scale equality follows from dual-defined modularity. -/
theorem scaleIdeal_eq (hπ : π ≠ 0) :
    L.scaleIdeal ⊤ = Ideal.span {π^s} := (hM.presentation hπ).scaleIdeal_eq

theorem pairingLattice_eq_scalar (hπ : π ≠ 0) (i : ℕ) :
    L.pairingLattice π i = L.scalarLattice ⊤ (π^(i-s)) :=
  (hM.presentation hπ).pairingLattice_eq_scalar hπ i

theorem pairingLattice_scaleIdeal (hπ : π ≠ 0) (i : ℕ) :
    L.scaleIdeal (L.pairingLattice π i) = Ideal.span {π^(2*(i-s)+s)} :=
  (hM.presentation hπ).pairingLattice_scaleIdeal hπ i

theorem occurring_scaleIdeal (hπ : π ≠ 0) :
    L.scaleIdeal (L.pairingLattice π s) = Ideal.span {π^s} :=
  (hM.presentation hπ).occurring_scaleIdeal

/-- A nonunit irreducible uniformizer makes the modular scale intrinsic. -/
theorem scale_unique (hπ : Irreducible π) {t : ℕ} (hT : L.IsModular π t) : s=t := by
  have he : Ideal.span {π^s} = Ideal.span {π^t} :=
    (hM.scaleIdeal_eq hπ.ne_zero).symm.trans (hT.scaleIdeal_eq hπ.ne_zero)
  exact Nat.le_antisymm ((DVR.span_pow_le_span_pow_iff π hπ t s).mp he.ge)
    ((DVR.span_pow_le_span_pow_iff π hπ s t).mp he.le)

end IsModular

/-- Dual-defined source modularity and scaled unimodular Gram data are equivalent. -/
theorem isModular_iff_nonempty_presentation (π : A) (s : ℕ) (hπ : π ≠ 0) :
    L.IsModular π s ↔ Nonempty (L.ScaledUnimodularGram π s) := by
  exact ⟨fun hM => ⟨hM.presentation hπ⟩, fun ⟨P⟩ => P.isModular hπ⟩

namespace ScaledUnimodularGram
variable [IsDiscreteValuationRing A] [CharZero A]
variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
variable {L} (D : DyadicBase A κ) {s : ℕ} (P : L.ScaledUnimodularGram D.uniformizer s)
include P

/-- The residual support bound at the single occurring scale. -/
theorem residual_subsingleton {i : ℕ} (hi : s+D.ramificationIndex < i) :
    Subsingleton (L.Residual D i) :=
  L.residual_subsingleton_of_bound D P.gramScaleBound hi

theorem residualSupport_subset : L.residualSupport D ⊆ Set.Iic (s+D.ramificationIndex) :=
  L.residualSupport_subset_of_bound D P.gramScaleBound

/-- The conditional canonical weight bound is supplied for this occurring scale. -/
theorem canonicalWeightExponent_bound :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s ≤
      D.ramificationIndex+s := by
  have h := L.canonical_weightExponent_bound D s P.occurring_scaleIdeal
  rw [← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

end ScaledUnimodularGram

namespace IsModular
variable [IsDiscreteValuationRing A] [CharZero A]
variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
variable {L} (D : DyadicBase A κ) {s : ℕ} (hM : L.IsModular D.uniformizer s)
include hM

/-- Support bound for a modular lattice, without a matrix-data input. -/
theorem residual_subsingleton {i : ℕ} (hi : s+D.ramificationIndex < i) :
    Subsingleton (L.Residual D i) :=
  (hM.presentation D.uniformizer_irreducible.ne_zero).residual_subsingleton D hi

theorem residualSupport_subset : L.residualSupport D ⊆ Set.Iic (s+D.ramificationIndex) :=
  (hM.presentation D.uniformizer_irreducible.ne_zero).residualSupport_subset D

theorem canonicalWeightExponent_bound :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s ≤
      D.ramificationIndex+s :=
  (hM.presentation D.uniformizer_irreducible.ne_zero).canonicalWeightExponent_bound D

end IsModular
end LocalDensityMass.BasedLattice
