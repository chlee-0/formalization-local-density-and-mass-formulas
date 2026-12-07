import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IntegralMuScheme

/-! Integral cyclic spectral projectors, on the entire module.
The functional calculus uses the polynomial quotient splitting. -/
noncomputable section
open Polynomial Module
open scoped BigOperators

namespace LocalDensityMass.CyclicCharacters
universe u
open PolynomialCyclicSplit
variable {O : Type u} [CommRing O] (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)

omit [NeZero l] in
include ha in
/-- Every old character value has l-th power one. -/
theorem value_pow (i : IntegralCyclicScheme.labels.{u} l) : character l a i ^ l = 1 := by
  change (a ^ i.down.toAdd.val) ^ l = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]

include ha in
/-- Every character value is an unit, with its inverse given by the inverse label. -/
theorem value_unit (i : IntegralCyclicScheme.labels.{u} l) : IsUnit (character l a i) := by
  have h (c d : IntegralCyclicScheme.labels.{u} l) (hc : c * d = 1) :
      character l a c * character l a d = 1 := by
    rw [← character_mul l a ha, hc]
    simp [character]
  exact ⟨⟨character l a i, character l a i⁻¹, h i i⁻¹ (mul_inv_cancel i),
    h i⁻¹ i (inv_mul_cancel i)⟩,rfl⟩

/-- The retained Fin-index unit criterion gives all cyclic-label differences. -/
theorem difference_unit
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i ≠ j) :
    IsUnit (character l a i - character l a j) := by
  let ii := (ZMod.finEquiv l).symm i.down.toAdd
  let jj := (ZMod.finEquiv l).symm j.down.toAdd
  have hne : ii ≠ jj := by
    intro h
    apply hij
    have hh := congrArg (fun k : Fin l => (ULift.up (Multiplicative.ofAdd ((ZMod.finEquiv l) k)) : IntegralCyclicScheme.labels.{u} l)) h
    simpa [ii,jj] using hh
  have h := hu ii jj hne
  have hv (z : ZMod l) : ((ZMod.finEquiv l).symm z : ℕ) = z.val := by
    cases l with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  simpa only [ii,jj,hv,character] using h

include ha in
/-- Literal integral character orthogonality, before dividing by l. -/
theorem geometric_sum
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (i j : IntegralCyclicScheme.labels.{u} l) :
    (∑ r ∈ Finset.range l, character l a i⁻¹ ^ r * character l a j ^ r) =
      if i = j then (l : O) else 0 := by
  simp_rw [← mul_pow]
  have hi : character l a i * character l a i⁻¹ = 1 := by
    rw [← character_mul l a ha, mul_inv_cancel]
    simp [character]
  by_cases hij : i = j
  · subst j
    simp [mul_comm (character l a i⁻¹),hi]
  · rw [if_neg hij]
    have hp : (character l a i⁻¹ * character l a j) ^ l = 1 := by
      rw [mul_pow, value_pow l a ha, value_pow l a ha, one_mul]
    have hdiff : IsUnit (character l a i⁻¹ * character l a j - 1) := by
      have he : character l a i⁻¹ * character l a j - 1 =
          (character l a j - character l a i) * character l a i⁻¹ := by
        rw [sub_mul,hi]
        ring
      rw [he]
      exact (difference_unit l a hu j i (Ne.symm hij)).mul (value_unit l a ha i⁻¹)
    apply hdiff.mul_right_cancel
    rw [geom_sum_mul, hp, sub_self, zero_mul]

/-- Odd cyclic labels have no nonidentity self-inverse label. -/
theorem label_square_ne_one (hodd : Odd l) (i : IntegralCyclicScheme.labels.{u} l) (hi : i ≠ 1) :
    i * i ≠ 1 := by
  intro hii
  have hp : i ^ l = 1 := by
    simpa [IntegralCyclicScheme.labels] using (pow_card_eq_one (x := i))
  obtain ⟨k,hk⟩ := hodd
  have hl : l = 2*k+1 := by omega
  have he : i ^ l = i ^ (2*k+1) := congrArg (fun r : ℕ => i ^ r) hl
  rw [pow_add,pow_mul,show i ^ 2 = 1 by simpa [pow_two] using hii,
    one_pow,one_mul,pow_one] at he
  exact hi (he.symm.trans hp)

/-- The inverse of the retained unit l. No inverse of two. -/
def inverseOrder (hl : IsUnit (l : O)) : O := ↑hl.unit⁻¹

omit [NeZero l] in
@[simp] theorem inverseOrder_mul (hl : IsUnit (l : O)) : inverseOrder l hl * (l : O) = 1 := by
  simpa only [inverseOrder, hl.unit_spec] using hl.unit.inv_mul

include ha in
/-- The literal Fourier function equals the complete characteristic function. -/
theorem fourier_delta
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (hl : IsUnit (l : O)) (i : IntegralCyclicScheme.labels.{u} l) :
    inverseOrder l hl • (∑ r ∈ Finset.range l,
      character l a i⁻¹ ^ r • (character l a) ^ r) = Pi.single i (1 : O) := by
  ext j
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.pow_apply, smul_eq_mul]
  rw [geometric_sum l a ha hu]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij,Ne.symm hij]

end LocalDensityMass.CyclicCharacters

namespace LocalDensityMass.CyclicCharacterProjectors
universe u v
open PolynomialCyclicSplit
variable {O : Type u} [CommRing O] [Nontrivial O]
  (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  {M : Type v} [AddCommGroup M] [Module O M]
  (T : Module.End O M) (hT : T ^ l = 1)

/-- Full quotient evaluation in the possibly noncommutative endomorphism ring. -/
def calculus : coordinate (O := O) l →ₐ[O] Module.End O M :=
  Ideal.Quotient.liftₐ (Ideal.span {polynomial (O := O) l}) (aeval T) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    have hp : aeval T (polynomial (O := O) l) = 0 := by
      simp [polynomial, hT]
    simp [hp])

omit [Nontrivial O] [NeZero l] in
@[simp] theorem calculus_mk (f : O[X]) :
    calculus l T hT (AdjoinRoot.mk (polynomial (O := O) l) f) = aeval T f := rfl

omit [Nontrivial O] [NeZero l] in
@[simp] theorem calculus_root :
    calculus l T hT (AdjoinRoot.root (polynomial (O := O) l)) = T := by
  change aeval T X = T
  simp

/-- The function algebra acts through the retained integral operator. -/
def functional : (IntegralCyclicScheme.labels.{u} l → O) →ₐ[O] Module.End O M :=
  (calculus l T hT).comp (labelledSplitting l a ha hu).symm.toAlgHom

theorem functional_character : functional l a ha hu T hT (character l a) = T := by
  rw [← labelledSplitting_root l a ha hu]
  change calculus l T hT ((labelledSplitting l a ha hu).symm
    ((labelledSplitting l a ha hu) (AdjoinRoot.root (polynomial (O := O) l)))) = T
  rw [AlgEquiv.symm_apply_apply, calculus_root]

/-- Complete characteristic function of one cyclic label. -/
def delta (i : IntegralCyclicScheme.labels.{u} l) : IntegralCyclicScheme.labels.{u} l → O :=
  Pi.single i 1

/-- The integral spectral projector. -/
def projector (i : IntegralCyclicScheme.labels.{u} l) : Module.End O M :=
  functional l a ha hu T hT (delta l i)

/-- Full orthogonality and idempotence, without any field or rank hypothesis. -/
theorem projector_mul (i j : IntegralCyclicScheme.labels.{u} l) :
    projector l a ha hu T hT i * projector l a ha hu T hT j =
      if i = j then projector l a ha hu T hT i else 0 := by
  have h : delta (O := O) l i * delta l j = if i = j then delta l i else 0 := by
    ext k
    by_cases hij : i = j
    · subst j
      by_cases hk : k = i <;> simp [delta, Pi.single_apply, hk]
    · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [delta, Pi.single_apply]
  change functional l a ha hu T hT (delta l i) * functional l a ha hu T hT (delta l j) = _
  rw [← map_mul, h]
  split_ifs <;> simp [projector]

/-- Every vector is the sum of its spectral projections. -/
theorem projector_sum : ∑ i, projector l a ha hu T hT i = 1 := by
  have h : ∑ i : IntegralCyclicScheme.labels.{u} l, delta (O := O) l i = 1 := by
    ext j
    simp [delta, Pi.single_apply]
  change ∑ i, functional l a ha hu T hT (delta l i) = _
  rw [← map_sum, h, map_one]

/-- The image of a projector has precisely the character eigenvalue. -/
theorem operator_projector (i : IntegralCyclicScheme.labels.{u} l) :
    T * projector l a ha hu T hT i = character l a i • projector l a ha hu T hT i := by
  have h : character l a * delta (O := O) l i = character l a i • delta l i := by
    ext j
    by_cases hj : j = i <;> simp [delta, hj]
  conv_lhs => lhs; rw [← functional_character l a ha hu T hT]
  change functional l a ha hu T hT (character l a) * functional l a ha hu T hT (delta l i) = _
  rw [← map_mul, h, map_smul]
  rfl

/-- Projected values belong to the eigenspace kernel. -/
theorem projector_mem (i : IntegralCyclicScheme.labels.{u} l) (x : M) :
    projector l a ha hu T hT i x ∈ T.eigenspace (character l a i) := by
  apply Module.End.mem_eigenspace_iff.mpr
  exact LinearMap.congr_fun (operator_projector l a ha hu T hT i) x

/-- Full evaluation on every eigenvector, including the zero vector. -/
theorem projector_apply_eigen (i j : IntegralCyclicScheme.labels.{u} l) (x : M)
    (hx : T x = character l a j • x) :
    projector l a ha hu T hT i x = if i = j then x else 0 := by
  by_cases hx0 : x = 0
  · subst x
    simp
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective ((labelledSplitting l a ha hu).symm (delta l i))
  have he : f.eval (character l a j) = delta (O := O) l i j := by
    have hh := congrArg (fun w => labelledSplitting l a ha hu w j) hf
    rw [AlgEquiv.apply_symm_apply, labelledSplitting_mk] at hh
    exact hh
  change calculus l T hT ((labelledSplitting l a ha hu).symm (delta l i)) x = _
  rw [← hf, calculus_mk, Module.End.aeval_apply_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hx,hx0⟩, he]
  by_cases hij : i = j <;> simp [delta, Pi.single_apply, hij, eq_comm]

/-- The literal eigenspace equals the full projector range. -/
theorem eigenspace_eq_range (i : IntegralCyclicScheme.labels.{u} l) :
    T.eigenspace (character l a i) = LinearMap.range (projector l a ha hu T hT i) := by
  apply le_antisymm
  · intro x hx
    refine ⟨x,?_⟩
    simpa using (projector_apply_eigen l a ha hu T hT i i x
      (Module.End.mem_eigenspace_iff.mp hx))
  · rintro x ⟨y,rfl⟩
    exact projector_mem l a ha hu T hT i y

/-- Explicit finite eigenspace decomposition. The inverse is the sum of inclusions. -/
def decomposition : M ≃ₗ[O] ((i : IntegralCyclicScheme.labels.{u} l) →
    T.eigenspace (character l a i)) where
  toFun x i := ⟨projector l a ha hu T hT i x, projector_mem l a ha hu T hT i x⟩
  invFun x := ∑ i, (x i : M)
  left_inv x := by
    have h := LinearMap.congr_fun (projector_sum l a ha hu T hT) x
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using h
  right_inv x := by
    ext i
    change projector l a ha hu T hT i (∑ j, (x j : M)) = (x i : M)
    rw [map_sum]
    have h (j : IntegralCyclicScheme.labels.{u} l) := projector_apply_eigen l a ha hu T hT i j (x j)
      (Module.End.mem_eigenspace_iff.mp (x j).property)
    simp_rw [h]
    simp
  map_add' x y := by ext i; exact (projector l a ha hu T hT i).map_add x y
  map_smul' r x := by ext i; exact (projector l a ha hu T hT i).map_smul r x

/-- The primitive character is sent to the operator. -/
theorem projector_fourier (hl : IsUnit (l : O)) (i : IntegralCyclicScheme.labels.{u} l) :
    projector l a ha hu T hT i = CyclicCharacters.inverseOrder l hl •
      (∑ r ∈ Finset.range l, character l a i⁻¹ ^ r • T ^ r) := by
  have h := CyclicCharacters.fourier_delta l a ha hu hl i
  change functional l a ha hu T hT (Pi.single i 1) = _
  rw [← h, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, map_pow, functional_character]

include ha hu hT in
/-- A nonidentity operator has a nonzero eigenspace at a nonidentity label. -/
theorem exists_nontrivial_eigen (hne : T ≠ 1) :
    ∃ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 ∧
      ∃ x : M, x ≠ 0 ∧ T x = character l a i • x := by
  by_contra h
  push_neg at h
  apply hne
  ext x
  have hz (i : IntegralCyclicScheme.labels.{u} l) (hi : i ≠ 1) :
      projector l a ha hu T hT i x = 0 := by
    by_contra hix
    exact h i hi _ hix (Module.End.mem_eigenspace_iff.mp (projector_mem l a ha hu T hT i x))
  have hs := LinearMap.congr_fun (projector_sum l a ha hu T hT) x
  simp only [LinearMap.sum_apply, Module.End.one_apply] at hs
  have hs1 : (∑ i, projector l a ha hu T hT i x) = projector l a ha hu T hT 1 x := by
    apply Finset.sum_eq_single 1
    · intro i _ hi
      exact hz i hi
    · simp
  have he := LinearMap.congr_fun (operator_projector l a ha hu T hT 1) x
  simp [character] at he
  change T x = x
  calc T x = T (projector l a ha hu T hT 1 x) := congrArg T (hs1.symm.trans hs).symm
       _ = projector l a ha hu T hT 1 x := he
       _ = x := hs1.symm.trans hs

omit [Nontrivial O] in
include ha hu in
/-- Bilinear isometry invariance gives orthogonality of all noninverse eigenspaces. -/
theorem pairing_orthogonal (B : LinearMap.BilinForm O M)
    (hB : ∀ x y, B (T x) (T y) = B x y)
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i * j ≠ 1)
    (x y : M) (hx : T x = character l a i • x) (hy : T y = character l a j • y) :
    B x y = 0 := by
  have hi : character l a (1 : IntegralCyclicScheme.labels.{u} l) = 1 := by simp [character]
  have hu' := CyclicCharacters.difference_unit l a hu (i*j) 1 hij
  rw [hi] at hu'
  have h := hB x y
  simp only [hx,hy,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  have he : (character l a (i*j) - 1) * B x y = 0 := by
    rw [character_mul l a ha]
    linear_combination h
  exact hu'.mul_left_cancel (he.trans (mul_zero _).symm)

omit [Nontrivial O] [NeZero l] in
/-- Over a DVR/PID, the eigenspace is finite free, including the zero eigenspace. -/
theorem eigenspace_finite_free [IsDomain O] [IsPrincipalIdealRing O]
    [Module.Finite O M] [Module.Free O M] (i : IntegralCyclicScheme.labels.{u} l) :
    Module.Finite O (T.eigenspace (character l a i)) ∧
      Module.Free O (T.eigenspace (character l a i)) := ⟨inferInstance,inferInstance⟩

end LocalDensityMass.CyclicCharacterProjectors
