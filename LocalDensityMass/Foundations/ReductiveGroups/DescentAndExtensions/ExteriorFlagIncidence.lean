import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagEquations

/-! # Contraction and incidence for exterior flag factors -/

open Module

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagIncidence

open exteriorPower (contract contract_ιMulti contract_ιMulti_mem_span)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m n : ℕ}

/-- Each vector in the represented span wedges to zero with the exterior product. -/
theorem ι_mul_ιMulti_eq_zero_of_mem_span (v : Fin (n + 1) → M) {w : M}
    (hw : w ∈ Submodule.span R (Set.range v)) :
    ExteriorAlgebra.ι R w * ExteriorAlgebra.ιMulti R (n + 1) v = 0 := by
  let wedgeWith := (LinearMap.mulRight R (ExteriorAlgebra.ιMulti R (n + 1) v)).comp
    (ExteriorAlgebra.ι R)
  have hspan : Submodule.span R (Set.range v) ≤ LinearMap.ker wedgeWith := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ExteriorAlgebra.ι R (v j) * ExteriorAlgebra.ιMulti R (n + 1) v = 0
    have h := (ExteriorAlgebra.ιMulti R (n + 2)).map_eq_zero_of_eq (Fin.cons (v j) v)
      (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
    rw [ExteriorAlgebra.ιMulti_succ_apply] at h
    simpa only [Matrix.vecTail, Fin.cons_zero, Fin.cons_comp_succ] using h
  exact LinearMap.mem_ker.mp (hspan hw)

/-- Inclusion of the represented spans implies the mixed contraction and wedge equations. -/
theorem contract_mul_eq_zero_of_span_le [IsReflexive R M]
    (u : Fin (m + 1) → M) (v : Fin (n + 1) → M)
    (h : Submodule.span R (Set.range u) ≤ Submodule.span R (Set.range v))
    (η : ⋀[R]^m (Dual R M)) :
    ExteriorAlgebra.ι R (contract R M m η (exteriorPower.ιMulti R (m + 1) u)) *
      (exteriorPower.ιMulti R (n + 1) v : ExteriorAlgebra R M) = 0 := by
  simpa only [exteriorPower.ιMulti_apply_coe] using
    ι_mul_ιMulti_eq_zero_of_mem_span v (h (contract_ιMulti_mem_span η u))

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_coordinate_duals {d : ℕ} {u : Fin d → V} (hu : LinearIndependent K u) :
    ∃ f : Fin d → Dual K V, ∀ i j, f i (u j) = if j = i then 1 else 0 := by
  let b := Basis.span hu
  choose f hf using fun (i : Fin d) ↦ LinearMap.exists_extend (b.coord i)
  refine ⟨f, fun i j ↦ ?_⟩
  have h := LinearMap.congr_fun (hf i) (b j)
  simpa [b, Basis.span_apply, Basis.coord_apply, Finsupp.single_apply, eq_comm] using h

private theorem det_coordinate_matrix {d : ℕ} (u : Fin d → V) (f : Fin d → Dual K V)
    (hf : ∀ i j, f i (u j) = if j = i then 1 else 0) :
    (Matrix.of fun i j ↦ f j (u i)).det = 1 := by
  have hM : (Matrix.of fun i j ↦ f j (u i)) = (1 : Matrix (Fin d) (Fin d) K) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hf]
  rw [hM, Matrix.det_one]

private theorem det_coordinates_skip_eq (u : Fin (m + 1) → V) (f : Fin (m + 1) → Dual K V)
    (hf : ∀ i j, f i (u j) = if j = i then 1 else 0) (i j : Fin (m + 1)) :
    (Matrix.of fun a b ↦ f (i.succAbove b) (u (j.succAbove a))).det =
      if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    have hdiag : ∀ a b : Fin m, f (i.succAbove a) (u (i.succAbove b)) =
        if b = a then 1 else 0 := by
      intro a b
      simp only [hf, Fin.succAbove_right_injective.eq_iff]
    simpa using
      det_coordinate_matrix (u ∘ i.succAbove) (f ∘ i.succAbove) hdiag
  · simp only [ite_eq_right h]
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro a
    simp only [Matrix.of_apply, hb, hf, ite_eq_right (Fin.succAbove_ne j a)]

private theorem contraction_cofactor_sum (u : Fin (m + 1) → V) (f : Fin (m + 1) → Dual K V)
    (hf : ∀ i j, f i (u j) = if j = i then 1 else 0) (i : Fin (m + 1)) :
    (∑ j : Fin (m + 1), ((-1 : K) ^ (j + m : ℕ) *
        (Matrix.of fun a b ↦ f (i.succAbove b) (u (j.succAbove a))).det) • u j) =
      (-1 : K) ^ (i + m : ℕ) • u i := by
  simp only [det_coordinates_skip_eq u f hf]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

/-- A simple exterior product is nonzero exactly when its factors are independent. -/
theorem ιMulti_ne_zero_iff_linearIndependent {d : ℕ} (u : Fin d → V) :
    exteriorPower.ιMulti K d u ≠ 0 ↔ LinearIndependent K u := by
  constructor
  · intro hu
    by_contra h
    exact hu ((exteriorPower.ιMulti K d).map_linearDependent u h)
  · intro hu hzero
    obtain ⟨f, hf⟩ := exists_coordinate_duals hu
    have h := exteriorPower.pairingDual_ιMulti_ιMulti (R := K) f u
    rw [hzero, map_zero, det_coordinate_matrix u f hf] at h
    exact zero_ne_one h

/-- A nonzero simple exterior factor represents a span of its exterior degree,
including the zero subspace in degree zero. -/
theorem finrank_span_of_ιMulti_ne_zero {d : ℕ} (u : Fin d → V)
    (hu : exteriorPower.ιMulti K d u ≠ 0) :
    Module.finrank K (Submodule.span K (Set.range u)) = d := by
  rw [Module.finrank_eq_card_basis (Basis.span ((ιMulti_ne_zero_iff_linearIndependent u).mp hu)),
    Fintype.card_fin]

/-- The empty family in exterior degree zero represents the zero subspace. -/
theorem span_range_fin_zero (u : Fin 0 → V) : Submodule.span K (Set.range u) = ⊥ := by
  have h : Set.range u = ∅ := by
    ext w
    constructor
    · rintro ⟨i, _⟩
      exact i.elim0
    · exact False.elim
  rw [h, Submodule.span_empty]

/-- The vectors wedging to zero with a nonzero pure exterior product are
exactly the vectors in its represented span. -/
theorem ι_mul_ιMulti_eq_zero_iff_mem_span (v : Fin (n + 1) → V)
    (hv : exteriorPower.ιMulti K (n + 1) v ≠ 0) (w : V) :
    ExteriorAlgebra.ι K w * (exteriorPower.ιMulti K (n + 1) v : ExteriorAlgebra K V) = 0 ↔
      w ∈ Submodule.span K (Set.range v) := by
  constructor
  · intro hw
    by_contra hn
    have hind := linearIndependent_finCons.mpr
      ⟨(ιMulti_ne_zero_iff_linearIndependent v).mp hv, hn⟩
    apply (ιMulti_ne_zero_iff_linearIndependent (Fin.cons w v)).mpr hind
    apply Subtype.ext
    change ExteriorAlgebra.ιMulti K (n + 2) (Fin.cons w v) = 0
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simpa only [Matrix.vecTail, Fin.cons_zero, Fin.cons_comp_succ,
      exteriorPower.ιMulti_apply_coe] using hw
  · intro hw
    simpa only [exteriorPower.ιMulti_apply_coe] using ι_mul_ιMulti_eq_zero_of_mem_span v hw

/-- Vanishing of all mixed contraction–wedge expressions implies inclusion
of the two represented spans for nonzero positive-degree pure factors. -/
theorem span_le_of_contraction_wedge_zero [IsReflexive K V]
    (u : Fin (m + 1) → V) (v : Fin (n + 1) → V)
    (hu : exteriorPower.ιMulti K (m + 1) u ≠ 0)
    (hv : exteriorPower.ιMulti K (n + 1) v ≠ 0)
    (hzero : ∀ η : ⋀[K]^m (Dual K V),
      ExteriorAlgebra.ι K (contract K V m η (exteriorPower.ιMulti K (m + 1) u)) *
        (exteriorPower.ιMulti K (n + 1) v : ExteriorAlgebra K V) = 0) :
    Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range v) := by
  obtain ⟨f, hf⟩ := exists_coordinate_duals ((ιMulti_ne_zero_iff_linearIndependent u).mp hu)
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let η := exteriorPower.ιMulti K m (f ∘ i.succAbove)
  have hi : contract K V m η (exteriorPower.ιMulti K (m + 1) u) =
      (-1 : K) ^ (i + m : ℕ) • u i := by
    rw [contract_ιMulti]
    simpa only [η, exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply] using
      contraction_cofactor_sum u f hf i
  have hm := (ι_mul_ιMulti_eq_zero_iff_mem_span v hv _).mp (hzero η)
  rw [hi] at hm
  have hnz : (-1 : K) ^ (i + m : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  change u i ∈ Submodule.span K (Set.range v)
  simpa only [smul_smul, inv_mul_cancel₀ hnz, one_smul] using
    (Submodule.span K (Set.range v)).smul_mem ((-1 : K) ^ (i + m : ℕ))⁻¹ hm

/-- The incidence criterion for nonzero pure factors of positive degrees. -/
theorem forall_contract_mul_eq_zero_iff_span_le [IsReflexive K V]
    (u : Fin (m + 1) → V) (v : Fin (n + 1) → V)
    (hu : exteriorPower.ιMulti K (m + 1) u ≠ 0)
    (hv : exteriorPower.ιMulti K (n + 1) v ≠ 0) :
    (∀ η : ⋀[K]^m (Dual K V),
      ExteriorAlgebra.ι K (contract K V m η (exteriorPower.ιMulti K (m + 1) u)) *
        (exteriorPower.ιMulti K (n + 1) v : ExteriorAlgebra K V) = 0) ↔
      Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range v) :=
  ⟨span_le_of_contraction_wedge_zero u v hu hv, contract_mul_eq_zero_of_span_le u v⟩

end Field

noncomputable section

open TauCeti BorelQuotientProperSupplier ExteriorFlagEquations
open ExteriorFlagFactorLocus (sliceRight sliceRight_tmul)
open TensorProductEquations (Vanishes)
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

section MixedMap

variable {A B E : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [Ring E] [Algebra k E]

/-- Multiplication after applying one linear map to each factor is linear on their tensor. -/
private def mixedPairMap (f : A →ₗ[k] E) (g : B →ₗ[k] E) : A ⊗[k] B →ₗ[k] E :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y ↦ f x * g y)
    (fun x x' y ↦ by simp only [map_add, add_mul])
    (fun c x y ↦ by simp only [map_smul, smul_mul_assoc])
    (fun x y y' ↦ by simp only [map_add, mul_add])
    (fun c x y ↦ by simp only [map_smul, mul_smul_comm]))

private theorem mixedPairMap_tmul (f : A →ₗ[k] E) (g : B →ₗ[k] E) (x : A) (y : B) :
    mixedPairMap f g (x ⊗ₜ[k] y) = f x * g y := by
  rfl

end MixedMap

section Slices

variable {A B T E : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup T] [Module k T] [AddCommGroup E] [Module k E]

private def sliceLeft (φ : Dual k A) : A ⊗[k] B →ₗ[k] B :=
  (sliceRight (E := B) φ).comp (TensorProduct.comm k A B).toLinearMap

private theorem sliceLeft_tmul (φ : Dual k A) (x : A) (y : B) :
    sliceLeft φ (x ⊗ₜ[k] y) = φ x • y := by
  simp only [sliceLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    sliceRight_tmul]

/-- Keep the initial two factors and evaluate their common tail. -/
def headPairSlice (ψ : Dual k T) : A ⊗[k] (B ⊗[k] T) →ₗ[k] A ⊗[k] B :=
  TensorProduct.map LinearMap.id (sliceRight ψ)

theorem headPairSlice_tmul (ψ : Dual k T) (x : A) (y : B) (z : T) :
    headPairSlice ψ (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = ψ z • (x ⊗ₜ[k] y) := by
  simp only [headPairSlice, TensorProduct.map_tmul, LinearMap.id_apply, sliceRight_tmul,
    TensorProduct.tmul_smul]

/-- The chosen linear maps all vanish on the tensor. -/
def MapsVanish (P : Set (A →ₗ[k] E)) (x : A) : Prop :=
  ∀ f ∈ P, f x = 0

private def pullbackMaps {J : Type u} (s : J → T →ₗ[k] A) (P : Set (A →ₗ[k] E)) :
    Set (T →ₗ[k] E) :=
  {L | ∃ j f, f ∈ P ∧ L = f.comp (s j)}

private theorem mapsVanish_pullback {J : Type u} (s : J → T →ₗ[k] A)
    (P : Set (A →ₗ[k] E)) (t : T) :
    MapsVanish (pullbackMaps s P) t ↔ ∀ j, MapsVanish P (s j t) := by
  constructor
  · exact fun h j f hf ↦ h _ ⟨j, f, hf, rfl⟩
  · rintro h _ ⟨j, f, hf, rfl⟩
    exact h j f hf

private theorem mapsVanish_union (P Q : Set (A →ₗ[k] E)) (x : A) :
    MapsVanish (P ∪ Q) x ↔ MapsVanish P x ∧ MapsVanish Q x := by
  constructor
  · exact fun h ↦ ⟨fun f hf ↦ h f (Or.inl hf), fun f hf ↦ h f (Or.inr hf)⟩
  · rintro ⟨hp, hq⟩ f (hf | hf)
    · exact hp f hf
    · exact hq f hf

private theorem mapsVanish_smul (P : Set (A →ₗ[k] E)) (a : k) {x : A}
    (h : MapsVanish P x) : MapsVanish P (a • x) := by
  intro f hf
  rw [map_smul, h f hf, smul_zero]

private theorem exists_dual_one (z : T) (hz : z ≠ 0) : ∃ ψ : Dual k T, ψ z = 1 := by
  let v : Unit → T := fun _ ↦ z
  have hv : LinearIndependent k v := linearIndependent_unique_iff.mpr hz
  obtain ⟨ψ, hψ⟩ := Module.exists_dual_forall_apply_eq_one (hv.linearIndepOn Set.univ)
  exact ⟨ψ, hψ () (Set.mem_univ _)⟩

private theorem mapsVanish_headPair (P : Set ((A ⊗[k] B) →ₗ[k] E))
    (x : A) (y : B) (z : T) (hz : z ≠ 0) :
    MapsVanish (pullbackMaps (headPairSlice (A := A) (B := B)) P) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) ↔
      MapsVanish P (x ⊗ₜ[k] y) := by
  simp only [mapsVanish_pullback, headPairSlice_tmul]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_dual_one (k := k) z hz
    simpa only [hψ, one_smul] using h ψ
  · exact fun h ψ ↦ mapsVanish_smul P (ψ z) h

private theorem mapsVanish_skipLeft (P : Set (B →ₗ[k] E)) (x : A) (y : B) (hx : x ≠ 0) :
    MapsVanish (pullbackMaps (sliceLeft (A := A)) P) (x ⊗ₜ[k] y) ↔ MapsVanish P y := by
  simp only [mapsVanish_pullback, sliceLeft_tmul]
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_dual_one (k := k) x hx
    simpa only [hφ, one_smul] using h φ
  · exact fun h φ ↦ mapsVanish_smul P (φ x) h

/-- Square each scalar coordinate of a pulled-back linear test. -/
def mapSquareEquations (P : Set (A →ₗ[k] E)) : Set (SymmetricAlgebra k (Dual k A)) :=
  {p | ∃ f ∈ P, ∃ ℓ : Dual k E,
    p = SymmetricAlgebra.ι k (Dual k A) (ℓ.comp f) *
      SymmetricAlgebra.ι k (Dual k A) (ℓ.comp f)}

theorem mapSquareEquations_homogeneous (P : Set (A →ₗ[k] E)) :
    mapSquareEquations P ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k A) 2 := by
  rintro _ ⟨f, _, ℓ, rfl⟩
  have h := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Dual k A) (ℓ.comp f)
  exact SetLike.mul_mem_graded h h

theorem vanishes_mapSquareEquations_iff (P : Set (A →ₗ[k] E)) (x : A) :
    Vanishes (mapSquareEquations P) x ↔ MapsVanish P x := by
  constructor
  · intro h f hf
    by_contra hn
    obtain ⟨ℓ, hℓ⟩ := exists_dual_one (k := k) (f x) hn
    have hzero := h _ ⟨f, hf, ℓ, rfl⟩
    have hone : (1 : k) = 0 := by
      simpa only [map_mul, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, LinearMap.comp_apply,
        hℓ, one_mul] using hzero
    exact one_ne_zero hone
  · rintro h _ ⟨f, hf, ℓ, rfl⟩
    simp only [map_mul, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, LinearMap.comp_apply,
      h f hf, map_zero, mul_zero]

theorem vanishes_mapSquareEquations_smul_iff (P : Set (A →ₗ[k] E)) (a : k)
    (ha : a ≠ 0) (x : A) :
    Vanishes (mapSquareEquations P) (a • x) ↔ Vanishes (mapSquareEquations P) x := by
  rw [vanishes_mapSquareEquations_iff, vanishes_mapSquareEquations_iff]
  refine ⟨fun h ↦ ?_, mapsVanish_smul P a⟩
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using mapsVanish_smul P a⁻¹ h

end Slices

section ContractionPair

variable {M : Type u} [AddCommGroup M] [Module k M] [IsReflexive k M] {r s : ℕ}

/-- A contraction followed by wedging gives a linear map on the tensor
of the two exterior powers. -/
def contractionPairMap (η : ⋀[k]^r (Dual k M)) :
    ((⋀[k]^(r + 1) M) ⊗[k] (⋀[k]^s M)) →ₗ[k] ExteriorAlgebra k M :=
  mixedPairMap ((ExteriorAlgebra.ι k).comp (contract k M r η)) (⋀[k]^s M).subtype

theorem contractionPairMap_tmul (η : ⋀[k]^r (Dual k M))
    (x : ⋀[k]^(r + 1) M) (y : ⋀[k]^s M) :
    contractionPairMap η (x ⊗ₜ[k] y) =
      ExteriorAlgebra.ι k (contract k M r η x) * (y : ExteriorAlgebra k M) :=
  mixedPairMap_tmul _ _ x y

/-- In lower degree zero there is no contraction condition. -/
def contractionPairMaps : (r s : ℕ) →
    Set (((⋀[k]^r M) ⊗[k] (⋀[k]^s M)) →ₗ[k] ExteriorAlgebra k M)
  | 0, _ => ∅
  | r + 1, s => Set.range (contractionPairMap (r := r) (s := s))

theorem mapsVanish_contractionPairMaps_succ_iff (x : ⋀[k]^(r + 1) M)
    (y : ⋀[k]^s M) :
    MapsVanish (contractionPairMaps (r + 1) s) (x ⊗ₜ[k] y) ↔
      ∀ η : ⋀[k]^r (Dual k M),
        ExteriorAlgebra.ι k (contract k M r η x) * (y : ExteriorAlgebra k M) = 0 := by
  constructor
  · intro h η
    exact (contractionPairMap_tmul η x y).symm.trans (h _ ⟨η, rfl⟩)
  · rintro h _ ⟨η, rfl⟩
    exact (contractionPairMap_tmul η x y).trans (h η)

end ContractionPair

section AdjacentSlices

variable {M : Type u} (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

variable {E : Type u} [AddCommGroup E] [Module k E]
  (P : (U V : Submodule k M) → Set (((topExteriorFactor G U).carrier ⊗[k] (topExteriorFactor G V).carrier) →ₗ[k] E))

/-- A nonzero flag tensor has nonzero factors and nonzero terminal scalar. -/
theorem flagTensor_nonzero_factors {d : ℕ} (W : Fin d → Submodule k M)
    (v : (i : Fin d) → (topExteriorFactor G (W i)).carrier) (a : k) (ht : flagTensor G W v a ≠ 0) :
    a ≠ 0 ∧ ∀ i, v i ≠ 0 := by
  induction d with
  | zero => exact ⟨ht, fun i ↦ i.elim0⟩
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let v' : (i : Fin d) → (topExteriorFactor G (W' i)).carrier := fun i ↦ v i.succ
      let t' := flagTensor G W' v' a
      have hxt : v 0 ⊗ₜ[k] t' ≠ 0 := ht
      have hx : v 0 ≠ 0 := by
        intro h
        exact hxt (by rw [h, TensorProduct.zero_tmul])
      have ht' : t' ≠ 0 := by
        intro h
        exact hxt (by rw [h, TensorProduct.tmul_zero])
      obtain ⟨ha, hv⟩ := ih W' v' ht'
      exact ⟨ha, Fin.cases hx hv⟩

/-- Pull each adjacent-pair test back to the full right-associated flag tensor. -/
def adjacentPairMaps : {d : ℕ} → (W : Fin d → Submodule k M) →
    Set ((exteriorFlagLine G W).carrier →ₗ[k] E)
  | 0, _ => ∅
  | 1, _ => ∅
  | d + 2, W =>
      let W' : Fin (d + 1) → Submodule k M := fun i ↦ W i.succ
      let W'' : Fin d → Submodule k M := fun i ↦ W' i.succ
      pullbackMaps (headPairSlice (T := (exteriorFlagLine G W'').carrier))
        (P (W 0) (W' 0)) ∪
      pullbackMaps (sliceLeft (A := (topExteriorFactor G (W 0)).carrier)) (adjacentPairMaps W')

/-- The empty and single-factor carriers have no adjacent-pair equations. -/
theorem adjacentPairMaps_empty (W : Fin 0 → Submodule k M) : adjacentPairMaps G P W = ∅ := rfl

theorem adjacentPairMaps_single (W : Fin 1 → Submodule k M) : adjacentPairMaps G P W = ∅ := rfl

/-- For a nonzero flag tensor the pulled-back maps detect exactly the
adjacent-pair conditions. -/
theorem mapsVanish_adjacentPairMaps_flagTensor_iff {d : ℕ} (W : Fin (d + 1) → Submodule k M)
    (v : (i : Fin (d + 1)) → (topExteriorFactor G (W i)).carrier) (a : k) (ht : flagTensor G W v a ≠ 0) :
    MapsVanish (adjacentPairMaps G P W) (flagTensor G W v a) ↔
      ∀ i : Fin d, MapsVanish (P (W i.castSucc) (W i.succ)) (v i.castSucc ⊗ₜ[k] v i.succ) := by
  induction d with
  | zero => simp [adjacentPairMaps, MapsVanish]
  | succ d ih =>
      let W' : Fin (d + 1) → Submodule k M := fun i ↦ W i.succ
      let W'' : Fin d → Submodule k M := fun i ↦ W' i.succ
      let v' : (i : Fin (d + 1)) → (topExteriorFactor G (W' i)).carrier := fun i ↦ v i.succ
      let x := v 0
      let y := v' 0
      let z := flagTensor G W'' (fun i ↦ v' i.succ) a
      let t' := flagTensor G W' v' a
      have hxt : x ⊗ₜ[k] t' ≠ 0 := ht
      have hx : x ≠ 0 := by
        intro h
        exact hxt (by rw [h, TensorProduct.zero_tmul])
      have ht' : t' ≠ 0 := by
        intro h
        exact hxt (by rw [h, TensorProduct.tmul_zero])
      have hyz : y ⊗ₜ[k] z ≠ 0 := ht'
      have hz : z ≠ 0 := by
        intro h
        exact hyz (by rw [h, TensorProduct.tmul_zero])
      let headMaps : Set ((exteriorFlagLine G W).carrier →ₗ[k] E) :=
        pullbackMaps (headPairSlice (T := (exteriorFlagLine G W'').carrier)) (P (W 0) (W' 0))
      let tailMaps : Set ((exteriorFlagLine G W).carrier →ₗ[k] E) :=
        pullbackMaps (sliceLeft (A := (topExteriorFactor G (W 0)).carrier)) (adjacentPairMaps G P W')
      change MapsVanish (headMaps ∪ tailMaps) (x ⊗ₜ[k] t') ↔ _
      refine (mapsVanish_union headMaps tailMaps (x ⊗ₜ[k] t')).trans ?_
      have hhead : MapsVanish headMaps (x ⊗ₜ[k] t') ↔ MapsVanish (P (W 0) (W' 0)) (x ⊗ₜ[k] y) :=
        mapsVanish_headPair _ x y z hz
      have htail : MapsVanish tailMaps (x ⊗ₜ[k] t') ↔ MapsVanish (adjacentPairMaps G P W') t' :=
        mapsVanish_skipLeft _ x t' hx
      refine (and_congr hhead (htail.trans (ih W' v' ht'))).trans ?_
      rw [Fin.forall_fin_succ]
      simp only [Fin.castSucc_zero, W', v', x, y, Fin.castSucc_succ]
      rfl

end AdjacentSlices

section AdjacentIncidence

variable {M : Type u} (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The homogeneous mixed-incidence equations on the flag carrier. -/
def adjacentIncidenceEquations {d : ℕ} (W : Fin d → Submodule k M) :
    Set (SymmetricAlgebra k (Dual k (exteriorFlagLine G W).carrier)) :=
  mapSquareEquations (adjacentPairMaps G
    (fun U V ↦ contractionPairMaps (Module.finrank k U) (Module.finrank k V)) W)

theorem adjacentIncidenceEquations_homogeneous {d : ℕ} (W : Fin d → Submodule k M) :
    adjacentIncidenceEquations G W ⊆
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (exteriorFlagLine G W).carrier) 2 :=
  mapSquareEquations_homogeneous _

/-- On a nonzero pure flag tensor the homogeneous equations detect all
adjacent contraction tests on the factors. -/
theorem vanishes_adjacentIncidenceEquations_flagTensor_iff {d : ℕ}
    (W : Fin (d + 1) → Submodule k M)
    (v : (i : Fin (d + 1)) → (topExteriorFactor G (W i)).carrier)
    (a : k) (ht : flagTensor G W v a ≠ 0) :
    Vanishes (adjacentIncidenceEquations G W) (flagTensor G W v a) ↔
      ∀ i : Fin d,
        MapsVanish (contractionPairMaps (Module.finrank k (W i.castSucc))
          (Module.finrank k (W i.succ))) (v i.castSucc ⊗ₜ[k] v i.succ) :=
  (vanishes_mapSquareEquations_iff _ _).trans
    (mapsVanish_adjacentPairMaps_flagTensor_iff G _ W v a ht)

end AdjacentIncidence

section RepresentedSpans

variable {M : Type u} [AddCommGroup M] [Module k M]

/-- A positive-degree pure factor represents the span of its wedge vectors.
In degree zero it represents the zero subspace. -/
def RepresentsSpan : (r : ℕ) → (⋀[k]^r M) → Submodule k M → Prop
  | 0, _, S => S = ⊥
  | r + 1, x, S =>
      ∃ v : Fin (r + 1) → M,
        exteriorPower.ιMulti k (r + 1) v = x ∧ Submodule.span k (Set.range v) = S

private theorem exists_representsSpan (r : ℕ) (x : ⋀[k]^r M)
    (hx : ExteriorFactorDecomposable r x) : ∃ S : Submodule k M, RepresentsSpan r x S := by
  cases r with
  | zero => exact ⟨⊥, rfl⟩
  | succ r =>
      obtain ⟨v, hv⟩ := hx
      exact ⟨Submodule.span k (Set.range v), v, hv, rfl⟩

private theorem representsSpan_decomposable {r : ℕ} {x : ⋀[k]^r M} {S : Submodule k M}
    (hS : RepresentsSpan r x S) : ExteriorFactorDecomposable r x := by
  cases r with
  | zero => exact True.intro
  | succ r =>
      obtain ⟨v, hv, _⟩ := hS
      exact ⟨v, hv⟩

/-- A nonzero representative gives a subspace of the prescribed dimension. -/
theorem representsSpan_finrank {r : ℕ} {x : ⋀[k]^r M} {S : Submodule k M}
    (hx : x ≠ 0) (hS : RepresentsSpan r x S) : Module.finrank k S = r := by
  cases r with
  | zero =>
      change S = ⊥ at hS
      subst S
      simp
  | succ r =>
      obtain ⟨v, rfl, rfl⟩ := hS
      exact finrank_span_of_ιMulti_ne_zero v hx

/-- For nonzero factors of ordered degrees the mixed test detects inclusion
of the represented subspaces. -/
theorem mapsVanish_contractionPairMaps_iff_le [IsReflexive k M] {r s : ℕ} (hrs : r ≤ s)
    {x : ⋀[k]^r M} {y : ⋀[k]^s M} (hx : x ≠ 0) (hy : y ≠ 0)
    {S T : Submodule k M} (hS : RepresentsSpan r x S) (hT : RepresentsSpan s y T) :
    MapsVanish (contractionPairMaps r s) (x ⊗ₜ[k] y) ↔ S ≤ T := by
  cases r with
  | zero =>
      change S = ⊥ at hS
      subst S
      exact ⟨fun _ ↦ bot_le, fun _ _ hf ↦ hf.elim⟩
  | succ r =>
      cases s with
      | zero => exact (Nat.not_succ_le_zero r hrs).elim
      | succ s =>
          obtain ⟨u, rfl, rfl⟩ := hS
          obtain ⟨v, rfl, rfl⟩ := hT
          exact (mapsVanish_contractionPairMaps_succ_iff _ _).trans
            (forall_contract_mul_eq_zero_iff_span_le u v hx hy)

end RepresentedSpans

section CombinedIncidence

open AlgebraicGeometry

variable {M : Type u} (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The factor and adjacent incidence equations in the flag carrier. -/
def flagIncidenceEquations {d : ℕ} (W : Fin d → Submodule k M) :
    Set (SymmetricAlgebra k (Dual k (exteriorFlagLine G W).carrier)) :=
  flagEquations G W ∪ adjacentIncidenceEquations G W

theorem flagIncidenceEquations_homogeneous {d : ℕ} (W : Fin d → Submodule k M) :
    flagIncidenceEquations G W ⊆
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (exteriorFlagLine G W).carrier) 2 :=
  Set.union_subset (flagEquations_homogeneous G W) (adjacentIncidenceEquations_homogeneous G W)

theorem vanishes_flagIncidenceEquations_smul_iff {d : ℕ} (W : Fin d → Submodule k M)
    (a : k) (ha : a ≠ 0) (t : (exteriorFlagLine G W).carrier) :
    Vanishes (flagIncidenceEquations G W) (a • t) ↔ Vanishes (flagIncidenceEquations G W) t := by
  let V := (exteriorFlagLine G W).carrier
  have hscale (c : k) {x : V} (hx : Vanishes (flagIncidenceEquations G W) x) :
      Vanishes (flagIncidenceEquations G W) (c • x) := by
    intro p hp
    change SymmetricAlgebra.lift (Dual.eval k V (c • x)) p = 0
    rw [map_smul (Dual.eval k V) c x,
      TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule k (Dual k V)
        (Dual.eval k V x) c (flagIncidenceEquations_homogeneous G W hp), hx p hp, smul_zero]
  refine ⟨fun h ↦ ?_, hscale a⟩
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hscale a⁻¹ h

private theorem vanishes_adjacentIncidenceEquations_flagTensor_iff_monotone {d : ℕ}
    (W : Fin d → Submodule k M) (hW : Monotone W)
    (v : (i : Fin d) → (topExteriorFactor G (W i)).carrier) (a : k) (ht : flagTensor G W v a ≠ 0)
    (S : Fin d → Submodule k M) (hS : ∀ i, RepresentsSpan (Module.finrank k (W i)) (v i) (S i)) :
    Vanishes (adjacentIncidenceEquations G W) (flagTensor G W v a) ↔ Monotone S := by
  cases d with
  | zero =>
      let P (U V : Submodule k M) :
          Set (((topExteriorFactor G U).carrier ⊗[k] (topExteriorFactor G V).carrier) →ₗ[k]
            ExteriorAlgebra k M) :=
        contractionPairMaps (Module.finrank k U) (Module.finrank k V)
      change Vanishes (mapSquareEquations (adjacentPairMaps G P W)) (flagTensor G W v a) ↔ _
      refine (vanishes_mapSquareEquations_iff (adjacentPairMaps G P W) (flagTensor G W v a)).trans ?_
      rw [adjacentPairMaps_empty G P W]
      exact ⟨fun _ i ↦ i.elim0, fun _ _ hf ↦ hf.elim⟩
  | succ d =>
      have hv := (flagTensor_nonzero_factors G W v a ht).2
      refine (vanishes_adjacentIncidenceEquations_flagTensor_iff G W v a ht).trans ?_
      rw [Fin.monotone_iff_le_succ]
      exact forall_congr' fun i ↦ mapsVanish_contractionPairMaps_iff_le
        (Submodule.finrank_mono (hW i.castSucc_le_succ))
        (hv i.castSucc) (hv i.succ) (hS i.castSucc) (hS i.succ)

/-- Nonzero solutions of the combined equations on the basis flag carrier
are precisely the flag tensors with nested represented spans of the prescribed ranks. -/
theorem vanishes_flagIncidenceEquations_iff {d : ℕ} (b : Basis (Fin d) k M)
    (t : (exteriorFlagLine G b.flag).carrier) (ht : t ≠ 0) :
    Vanishes (flagIncidenceEquations G b.flag) t ↔
      ∃ (v : (i : Fin (d + 1)) → (topExteriorFactor G (b.flag i)).carrier)
        (a : k) (S : Fin (d + 1) → Submodule k M),
        t = flagTensor G b.flag v a ∧ a ≠ 0 ∧ Monotone S ∧
          ∀ i, v i ≠ 0 ∧ RepresentsSpan (Module.finrank k (b.flag i)) (v i) (S i) ∧
            Module.finrank k (S i) = Module.finrank k (b.flag i) := by
  have hsplit : Vanishes (flagIncidenceEquations G b.flag) t ↔
      Vanishes (flagEquations G b.flag) t ∧ Vanishes (adjacentIncidenceEquations G b.flag) t := by
    constructor
    · exact fun h ↦ ⟨fun f hf ↦ h f (Or.inl hf), fun f hf ↦ h f (Or.inr hf)⟩
    · rintro ⟨hf, hi⟩ f (h | h)
      · exact hf f h
      · exact hi f h
  rw [hsplit]
  constructor
  · rintro ⟨hf, hi⟩
    obtain ⟨v, a, rfl, hfac⟩ := (vanishes_flagEquations_iff G b.flag t ht).mp hf
    have hs : ∀ i, ∃ S : Submodule k M, RepresentsSpan (Module.finrank k (b.flag i)) (v i) S :=
      fun i ↦ exists_representsSpan _ _ (hfac i)
    choose S hS using hs
    obtain ⟨ha, hv⟩ := flagTensor_nonzero_factors G b.flag v a ht
    have hmono :=
      (vanishes_adjacentIncidenceEquations_flagTensor_iff_monotone G b.flag b.flag_mono v a ht S hS).mp hi
    exact ⟨v, a, S, rfl, ha, hmono, fun i ↦ ⟨hv i, hS i, representsSpan_finrank (hv i) (hS i)⟩⟩
  · rintro ⟨v, a, S, rfl, _, hmono, hS⟩
    have hrep (i : Fin (d + 1)) := (hS i).2.1
    exact ⟨(vanishes_flagEquations_iff G b.flag _ ht).mpr
      ⟨v, a, rfl, fun i ↦ representsSpan_decomposable (hrep i)⟩,
      (vanishes_adjacentIncidenceEquations_flagTensor_iff_monotone G b.flag b.flag_mono v a ht S hrep).mpr hmono⟩

/-- The combined equations cut out a closed locus in the projective space. -/
def flagIncidenceLocus {d : ℕ} (W : Fin d → Submodule k M) :
    Set (ProjectiveSpectrum
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (exteriorFlagLine G W).carrier))) :=
  ProjectiveSpectrum.zeroLocus _ (flagIncidenceEquations G W)

theorem isClosed_flagIncidenceLocus {d : ℕ} (W : Fin d → Submodule k M) :
    IsClosed (flagIncidenceLocus G W) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

end CombinedIncidence

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagIncidence
