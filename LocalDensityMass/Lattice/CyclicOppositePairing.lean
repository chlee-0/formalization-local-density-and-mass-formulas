import LocalDensityMass.Foundations.Representations.CyclicCharacterProjectors

/-! Literal scalar extension of the integral eigenspaces and perfect opposite
pairings for the same cyclic operator. -/
noncomputable section
open Module TensorProduct
open scoped BigOperators

namespace LocalDensityMass.CyclicOppositePairing
universe u v
variable {O S : Type u} [CommRing O] [CommRing S] [Algebra O S]
  {M : Type v} [AddCommGroup M] [Module O M]

/-- Flat scalar extension of the literal eigenspace kernel, with no chosen basis. -/
def eigenBaseChange [Module.Flat O S] (T : Module.End O M) (c : O) :
    S ⊗[O] T.eigenspace c ≃ₗ[S] Module.End.eigenspace (T.baseChange S) (algebraMap O S c) := by
  have h : TensorProduct.AlgebraTensorModule.lTensor S S (T - c • 1) =
      T.baseChange S - (algebraMap O S c) • 1 := by
    change (T - c • 1).baseChange S = _
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one]
    ext x
    simp [Algebra.smul_def]
  exact (LinearEquiv.baseChange O S _ _ (LinearEquiv.ofEq _ _ (Module.End.eigenspace_def (f := T) (μ := c)))).trans
    ((LinearMap.tensorKerEquiv S S (T - c • 1)).trans
      (LinearEquiv.ofEq _ _ ((congrArg LinearMap.ker h).trans Module.End.eigenspace_def.symm)))

/-- The scalar eigenspace map is the entire tensor inclusion. -/
theorem eigenBaseChange_val [Module.Flat O S] (T : Module.End O M) (c : O)
    (x : S ⊗[O] T.eigenspace c) :
    (eigenBaseChange (S := S) T c x).val = (T.eigenspace c).subtype.baseChange S x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy
  | tmul s x =>
    simp only [eigenBaseChange, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      LinearEquiv.coe_ofEq_apply, LinearMap.tensorKerEquiv_apply, LinearMap.baseChange_tmul]
    rfl

/-- The inverse comparison also retains the full scalar inclusion. -/
theorem eigenBaseChange_symm_val [Module.Flat O S] (T : Module.End O M) (c : O)
    (x : Module.End.eigenspace (T.baseChange S) (algebraMap O S c)) :
    (T.eigenspace c).subtype.baseChange S ((eigenBaseChange T c).symm x) = x.val := by
  rw [← eigenBaseChange_val, LinearEquiv.apply_symm_apply]

/-- Every matrix entry of the scalar pairing is the scalar image. -/
theorem baseChange_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm O M) (b : Basis ι O M) :
    (B.baseChange S).toMatrix (b.baseChange S) =
      (B.toMatrix b).map (algebraMap O S) := by
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

/-- Injective scalar change and the same determinant preserve nondegeneracy. -/
theorem baseChange_nondegenerate [IsDomain O] [IsDomain S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm O M) (b : Basis ι O M)
    (hinj : Function.Injective (algebraMap O S)) (hn : B.Nondegenerate) :
    (B.baseChange S).Nondegenerate := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange S)).2
  rw [baseChange_matrix]
  have hd : algebraMap O S (B.toMatrix b).det = ((B.toMatrix b).map (algebraMap O S)).det := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_det (algebraMap O S) (B.toMatrix b)
  rw [← hd]
  exact fun h => (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hn
    (hinj (h.trans (map_zero _).symm))

/-- Symmetry of the form survives full scalar extension. -/
theorem baseChange_symmetric (B : LinearMap.BilinForm O M) (hs : B.IsSymm) :
    (B.baseChange S).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange S (LinearMap.BilinForm.isSymm_iff.mp hs))

/-- Whole isometry invariance commutes with scalar extension. -/
theorem baseChange_preserves (T : Module.End O M) (B : LinearMap.BilinForm O M)
    (hB : ∀ x y, B (T x) (T y) = B x y) (x y : S ⊗[O] M) :
    B.baseChange S (T.baseChange S x) (T.baseChange S y) = B.baseChange S x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t w => simp only [LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, hB]

variable [Nontrivial O] (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  (T : Module.End O M) (hT : T ^ l = 1)
open PolynomialCyclicSplit CyclicCharacterProjectors

/-- Restriction of the pairing to two eigenspace kernels. -/
def pairing (B : LinearMap.BilinForm O M) (i j : IntegralCyclicScheme.labels.{u} l) :
    T.eigenspace (character l a i) →ₗ[O]
      T.eigenspace (character l a j) →ₗ[O] O :=
  B.compl₁₂ (T.eigenspace (character l a i)).subtype
    (T.eigenspace (character l a j)).subtype

include ha hu hT in
/-- The full decomposition and nondegeneracy separate opposite eigenspaces. -/
theorem separating_left (B : LinearMap.BilinForm O M) (hn : B.Nondegenerate)
    (hB : ∀ x y, B (T x) (T y) = B x y)
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i*j = 1)
    (x : T.eigenspace (character l a i))
    (hx : ∀ y : T.eigenspace (character l a j), B x.val y.val = 0) : x = 0 := by
  apply Subtype.ext
  apply hn.1 x.val
  intro y
  have hs := LinearMap.congr_fun (projector_sum l a ha hu T hT) y
  simp only [LinearMap.sum_apply, Module.End.one_apply] at hs
  rw [← hs, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = j
  · subst k
    exact hx ⟨projector l a ha hu T hT j y, projector_mem l a ha hu T hT j y⟩
  · apply pairing_orthogonal l a ha hu T B hB i k _ x.val _
      (Module.End.mem_eigenspace_iff.mp x.property)
      (Module.End.mem_eigenspace_iff.mp (projector_mem l a ha hu T hT k y))
    intro he
    exact hk (mul_left_cancel (he.trans hij.symm))

include ha hu hT in
/-- The sum of opposite eigenspaces is nondegenerate under the form. -/
theorem opposite_sum_nondegenerate (B : LinearMap.BilinForm O M) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (hB : ∀ x y, B (T x) (T y) = B x y)
    (i : IntegralCyclicScheme.labels.{u} l) :
    (B.restrict (T.eigenspace (character l a i) ⊔ T.eigenspace (character l a i⁻¹))).Nondegenerate := by
  let W := T.eigenspace (character l a i) ⊔ T.eigenspace (character l a i⁻¹)
  have hl (x : W) (hx : ∀ y : W, B x.val y.val = 0) : x = 0 := by
    apply Subtype.ext
    apply hn.1 x.val
    intro y
    have hsum := LinearMap.congr_fun (projector_sum l a ha hu T hT) y
    simp only [LinearMap.sum_apply, Module.End.one_apply] at hsum
    rw [← hsum, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst k
      exact hx ⟨projector l a ha hu T hT i y, (show T.eigenspace (character l a i) ≤ W from le_sup_left) (projector_mem l a ha hu T hT i y)⟩
    by_cases hkj : k = i⁻¹
    · subst k
      exact hx ⟨projector l a ha hu T hT i⁻¹ y, (show T.eigenspace (character l a i⁻¹) ≤ W from le_sup_right) (projector_mem l a ha hu T hT i⁻¹ y)⟩
    obtain ⟨v,hv,w,hw,hxw⟩ := Submodule.mem_sup.mp x.property
    rw [← hxw, map_add, LinearMap.add_apply]
    have hik : i*k ≠ 1 := fun h => hkj (mul_left_cancel (h.trans (mul_inv_cancel i).symm))
    have hjk : i⁻¹*k ≠ 1 := fun h => hki (mul_left_cancel (h.trans (inv_mul_cancel i).symm))
    rw [pairing_orthogonal l a ha hu T B hB i k hik v _
      (Module.End.mem_eigenspace_iff.mp hv)
      (Module.End.mem_eigenspace_iff.mp (projector_mem l a ha hu T hT k y)),
      pairing_orthogonal l a ha hu T B hB i⁻¹ k hjk w _
        (Module.End.mem_eigenspace_iff.mp hw)
        (Module.End.mem_eigenspace_iff.mp (projector_mem l a ha hu T hT k y)), zero_add]
  exact ⟨fun x hx => hl x hx,
    fun y hy => hl y (fun x => (hs.eq _ _).trans (hy x))⟩

end LocalDensityMass.CyclicOppositePairing
namespace LocalDensityMass.CyclicOppositePairing
universe u v
open PolynomialCyclicSplit CyclicCharacterProjectors
variable {O : Type u} [Field O] {M : Type v} [AddCommGroup M] [Module O M]
  [FiniteDimensional O M]
  (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  (T : Module.End O M) (hT : T ^ l = 1)
include ha hu hT

/-- Both literal opposite-pairing maps to the full dual spaces are bijective. -/
theorem perfect (B : LinearMap.BilinForm O M) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (hB : ∀ x y, B (T x) (T y) = B x y)
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i*j = 1) :
    Function.Bijective (pairing l a T B i j) ∧
      Function.Bijective (pairing l a T B i j).flip := by
  let p := pairing l a T B i j
  have hleft : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply separating_left l a ha hu T hT B hn hB i j hij x
    intro y
    exact LinearMap.congr_fun hx y
  have hright : Function.Injective p.flip := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    apply separating_left l a ha hu T hT B hn hB j i (by simpa [mul_comm] using hij) y
    intro x
    rw [hs.eq]
    exact LinearMap.congr_fun hy x
  exact ⟨⟨hleft, (LinearMap.flip_injective_iff₁ (B := p)).mp hright⟩,
    ⟨hright, by simpa using ((LinearMap.flip_injective_iff₁ (B := p.flip)).mp (by simpa using hleft))⟩⟩

/-- Opposite-eigenspace identification with the entire linear dual. -/
def dualEquiv (B : LinearMap.BilinForm O M) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (hB : ∀ x y, B (T x) (T y) = B x y)
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i*j = 1) :
    T.eigenspace (character l a i) ≃ₗ[O]
      Module.Dual O (T.eigenspace (character l a j)) :=
  LinearEquiv.ofBijective (pairing l a T B i j) (perfect l a ha hu T hT B hn hs hB i j hij).1

end LocalDensityMass.CyclicOppositePairing

namespace LocalDensityMass.CyclicOppositePairing
universe u v
open PolynomialCyclicSplit
variable {O K : Type u} [CommRing O] [Field K] [Algebra O K]
  {M : Type v} [AddCommGroup M] [Module O M]
  (l : ℕ) [NeZero l] (a : O) (T : Module.End O M)

omit [NeZero l] in
@[simp] theorem character_map (i : IntegralCyclicScheme.labels.{u} l) :
    character l (algebraMap O K a) i = algebraMap O K (character l a i) := by
  simp only [character, map_pow]

/-- The labelled integral eigenspace, localized into the same labelled field eigenspace. -/
def labelledEigenBaseChange [Module.Flat O K] (i : IntegralCyclicScheme.labels.{u} l) :
    K ⊗[O] T.eigenspace (character l a i) ≃ₗ[K]
      Module.End.eigenspace (T.baseChange K) (algebraMap O K (character l a i)) :=
  eigenBaseChange T (character l a i)

omit [NeZero l] in
/-- Every localized vector retains the tensor inclusion. -/
theorem labelledEigenBaseChange_val [Module.Flat O K] (i : IntegralCyclicScheme.labels.{u} l)
    (x : K ⊗[O] T.eigenspace (character l a i)) :
    (labelledEigenBaseChange l a T i x).val =
      (T.eigenspace (character l a i)).subtype.baseChange K x :=
  eigenBaseChange_val T (character l a i) x

/-- Pairing on the tensor extensions of the integral eigenspaces. -/
def extendedPairing (B : LinearMap.BilinForm O M) (i j : IntegralCyclicScheme.labels.{u} l) :
    (K ⊗[O] T.eigenspace (character l a i)) →ₗ[K]
      (K ⊗[O] T.eigenspace (character l a j)) →ₗ[K] K :=
  (B.baseChange K).compl₁₂ ((T.eigenspace (character l a i)).subtype.baseChange K)
    ((T.eigenspace (character l a j)).subtype.baseChange K)

omit [NeZero l] in
/-- All integral pairing coefficients agree, on both full scalar tensor arguments. -/
theorem extendedPairing_tmul (B : LinearMap.BilinForm O M)
    (i j : IntegralCyclicScheme.labels.{u} l) (s t : K)
    (x : T.eigenspace (character l a i)) (y : T.eigenspace (character l a j)) :
    extendedPairing (K := K) l a T B i j (s ⊗ₜ[O] x) (t ⊗ₜ[O] y) =
      algebraMap O K (B x.val y.val) * (s*t) := by
  simp only [extendedPairing, LinearMap.compl₁₂_apply, LinearMap.baseChange_tmul,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  rfl

omit [NeZero l] in
/-- Total isotropy of the integral kernel survives on all localized vectors. -/
theorem extended_isotropic_of_integral (B : LinearMap.BilinForm O M)
    (i : IntegralCyclicScheme.labels.{u} l)
    (hz : ∀ x y : T.eigenspace (character l a i), B x.val y.val = 0)
    (x y : K ⊗[O] T.eigenspace (character l a i)) :
    extendedPairing (K := K) l a T B i i x y = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_zero]
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
    | tmul t w => rw [extendedPairing_tmul, hz, map_zero, zero_mul]

/-- Both full dual maps of the localized integral pairing are bijective. -/
theorem extended_perfect [Module.Flat O K] [FiniteDimensional K (K ⊗[O] M)]
    (ha : a ^ l = 1)
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (hT : T ^ l = 1) (B : LinearMap.BilinForm O M)
    (hn : (B.baseChange K).Nondegenerate) (hs : B.IsSymm)
    (hB : ∀ x y, B (T x) (T y) = B x y)
    (i j : IntegralCyclicScheme.labels.{u} l) (hij : i*j = 1) :
    Function.Bijective (extendedPairing (K := K) l a T B i j) ∧
      Function.Bijective (extendedPairing (K := K) l a T B i j).flip := by
  have ha' : (algebraMap O K a) ^ l = 1 := by rw [← map_pow, ha, map_one]
  have hu' : ∀ i j : Fin l, i ≠ j →
      IsUnit ((algebraMap O K a) ^ (i : ℕ) - (algebraMap O K a) ^ (j : ℕ)) := by
    intro i j h
    simpa only [map_sub, map_pow] using (hu i j h).map (algebraMap O K)
  have hT' : (T.baseChange K) ^ l = 1 := by rw [← LinearMap.baseChange_pow, hT]; simp
  let p := (B.baseChange K).compl₁₂
    (Module.End.eigenspace (T.baseChange K) (algebraMap O K (character l a i))).subtype
    (Module.End.eigenspace (T.baseChange K) (algebraMap O K (character l a j))).subtype
  have hp : Function.Bijective p ∧ Function.Bijective p.flip := by
    have hp0 := perfect l (algebraMap O K a) ha' hu' (T.baseChange K) hT'
      (B.baseChange K) hn (baseChange_symmetric B hs) (baseChange_preserves T B hB) i j hij
    unfold pairing at hp0
    rw [character_map (O := O) (K := K) l a i, character_map (O := O) (K := K) l a j] at hp0
    exact hp0
  let ei := labelledEigenBaseChange (K := K) l a T i
  let ej := labelledEigenBaseChange (K := K) l a T j
  have he : extendedPairing (K := K) l a T B i j = p.compl₁₂ ei.toLinearMap ej.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change B.baseChange K _ _ = B.baseChange K (ei x).val (ej y).val
    rw [labelledEigenBaseChange_val, labelledEigenBaseChange_val]
  rw [he]
  exact ⟨((LinearEquiv.congrLeft K K ej).symm.bijective.comp hp.1).comp ei.bijective,
    ((LinearEquiv.congrLeft K K ei).symm.bijective.comp hp.2).comp ej.bijective⟩

end LocalDensityMass.CyclicOppositePairing
