import LocalDensityMass.Invariants.NormCongruenceJordanSummand
import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The normalized constituent in the nondegenerate quotient of
Proposition 7.3, and its restriction to the norm image at defect two. -/

noncomputable section
namespace LocalDensityMass.BasedLattice.JordanAssembly

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    {n : ℕ} {L : BasedLattice A F n} (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (j : J.index)
local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible.ne_zero
local notation "i" => J.scale j
local notation "M" => J.normalizedBlock hπ j
local notation "e" => J.blockPairingEmbedding hπ j

local instance jordanPairingQuotientModule {m : ℕ} (K : BasedLattice A F m) (s : ℕ) :
    Module κ (K.PairingNondegenerateQuotient π s) :=
  K.pairingNondegenerateModule π s D.reduction D.reduction_kernel D.reduction_surjective

local notation "E₀" => BasedLattice.PairingNondegenerateQuotient (J.normalizedBlock hπ j) π 0
local notation "Eᵢ" => L.PairingNondegenerateQuotient π i
local notation "X₀" => BasedLattice.pairingRadicalIn (J.normalizedBlock hπ j) D 0
local notation "Xᵢ" => L.pairingRadicalIn D i
local notation "B₀" => BasedLattice.pairingNondegenerateForm (J.normalizedBlock hπ j) π 0 D.reduction
  D.reduction_kernel D.reduction_surjective hπ
local notation "Bᵢ" => L.pairingNondegenerateForm π i D.reduction
  D.reduction_kernel D.reduction_surjective hπ

private def pairingQuotientMapA : E₀ →ₗ[A] Eᵢ :=
  (X₀).mapQ Xᵢ ((e).comp ((M).pairingLattice π 0).subtype) (by
    intro x hx
    change x.val ∈ (M).pairingRadicalLattice π 0 at hx
    rw [(M).unimodular_pairingRadical D (J.normalizedBlock_modular hπ j)] at hx
    obtain ⟨y, _, hy⟩ := ((M).mem_scalarLattice ⊤ π x.val).mp hx
    change J.decomposition.embedding j x.val ∈ L.pairingRadicalLattice π i
    rw [← hy, map_smul]
    exact L.pairingRadicalLattice_smul_mem π i (e y))

private def pairingQuotientMap : E₀ →ₗ[κ] Eᵢ :=
  ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel X₀
      (fun x => (M).pairingPiMultiple_le_X π 0 ⟨x, rfl⟩))
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel Xᵢ
      (fun x => L.pairingPiMultiple_le_X π i ⟨x, rfl⟩))
    (pairingQuotientMapA D J j)

private theorem pairingQuotientMap_pairing (x y : E₀) :
    Bᵢ (pairingQuotientMap D J j x) (pairingQuotientMap D J j y) = B₀ x y := by
  obtain ⟨x, rfl⟩ := (X₀).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (X₀).mkQ_surjective y
  change D.reduction (L.integralPairingValue π i (e x.val) (e y.val)) =
    D.reduction ((M).integralPairingValue π 0 x y)
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero i hπ)
  rw [L.integralPairingValue_spec]
  change L.h (J.decomposition.embedding j x.val) (J.decomposition.embedding j y.val) = _
  rw [J.normalizedBlock_pairing hπ j]
  have h := (M).integralPairingValue_spec π 0 x y
  rw [show (M).integralPairingValue π 0 x y = (M).h x.val y.val by
    simpa only [pow_zero, one_mul] using h]

/-- Projection of the normalized constituent into the ambient quotient
by the pairing radical induces an isomorphism at its occupied scale. -/
def normalizedBlockPairingEquiv : E₀ ≃ₗ[κ] Eᵢ := by
  let f := pairingQuotientMap D J j
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change x = 0
    have hz : f x = 0 := LinearMap.mem_ker.mp hx
    apply ((M).pairingNondegenerateForm_nondegenerate π 0 D.reduction
      D.reduction_kernel D.reduction_surjective hπ).1 x
    intro y
    rw [← pairingQuotientMap_pairing D J j x y]
    change Bᵢ (f x) (f y) = 0
    rw [hz, map_zero, LinearMap.zero_apply]
  letI := (M).pairingNondegenerate_finiteDimensional 0 D
  letI := L.pairingNondegenerate_finiteDimensional i D
  have hdim : Module.finrank κ E₀ = Module.finrank κ Eᵢ := by
    rw [(M).canonicalPairingQuotient_finrank 0 D, L.canonicalPairingQuotient_finrank i D,
      (J.normalizedBlock_modular hπ j).jordanRank (M) D, L.jordanRank_eq_block D J j]
  exact LinearEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf⟩

@[simp] theorem normalizedBlockPairingEquiv_mk (x : (M).pairingLattice π 0) :
    normalizedBlockPairingEquiv D J j ((X₀).mkQ x) = (Xᵢ).mkQ (e x.val) :=
  rfl

theorem normalizedBlockPairingEquiv_pairing (x y : E₀) :
    Bᵢ (normalizedBlockPairingEquiv D J j x) (normalizedBlockPairingEquiv D J j y) =
      B₀ x y :=
  pairingQuotientMap_pairing D J j x y

private theorem mem_normImage_iff {m : ℕ} (K : BasedLattice A F m) (s : ℕ)
    (z : K.PairingNondegenerateQuotient π s) :
    z ∈ K.normImage D s ↔
      z ∈ (K.normLatticeIn D s).map (K.pairingRadicalIn D s).mkQ := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (K.radicalNormIntersection D s) q
    exact ⟨⟨x.val, x.property.1⟩, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨x.val, hx⟩, rfl⟩

private theorem block_norm_mem (u : Fin (J.rank j) → A) :
    e u ∈ L.normLatticeIn D i ↔ u ∈ (M).normLattice π 0 := by
  change (J.decomposition.embedding j u ∈ L.pairingLattice π i ∧
      (2 : A) * π ^ i ∣ L.Q (J.decomposition.embedding j u)) ↔
    (u ∈ (M).pairingLattice π 0 ∧ (2 : A) * π ^ 0 ∣ (M).Q u)
  rw [J.normalizedBlock_norm hπ j u, mul_comm (2 : A) (π ^ i),
    mul_dvd_mul_iff_left (pow_ne_zero _ hπ)]
  have hu : u ∈ (M).pairingLattice π 0 := by simp [pairingLattice]
  simp only [J.block_pairing_mem hπ j u, hu, true_and, pow_zero, mul_one]

/-- At codimension two the same quotient map carries the whole normalized norm
image onto the whole ambient norm image. -/
theorem normalizedBlockPairingEquiv_map_normImage (hμ : L.normImageDefect D i = 2) :
    ((M).normImage D 0).map (normalizedBlockPairingEquiv D J j).toLinearMap =
      L.normImage D i := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (mem_normImage_iff D (M) 0 x).mp hx
    change normalizedBlockPairingEquiv D J j ((X₀).mkQ u) ∈ L.normImage D i
    rw [normalizedBlockPairingEquiv_mk]
    apply (mem_normImage_iff D L i _).mpr
    exact ⟨e u.val, (block_norm_mem D J j u.val).mpr hu, rfl⟩
  · intro z hz
    have h := (mem_normImage_iff D L i z).mp hz
    rw [← (J.block_normCongruence_and_normImage_of_defect_two D j hμ).2] at h
    obtain ⟨u, hu, rfl⟩ := h
    have huB := hu.1
    obtain ⟨v, rfl⟩ := hu.2
    have hv := (block_norm_mem D J j v).mp huB
    let w : (M).pairingLattice π 0 := ⟨v, hv.1⟩
    refine ⟨(X₀).mkQ w, (mem_normImage_iff D (M) 0 _).mpr ⟨w, hv, rfl⟩, ?_⟩
    exact normalizedBlockPairingEquiv_mk D J j w

/-- The normalized norm image is transported by restriction of the same map
of nondegenerate quotients. -/
def normalizedBlockNormImageEquiv (hμ : L.normImageDefect D i = 2) :
    (M).NormImage D 0 ≃ₗ[κ] L.NormImage D i :=
  (normalizedBlockPairingEquiv D J j).ofSubmodules ((M).normImage D 0)
    (L.normImage D i) (normalizedBlockPairingEquiv_map_normImage D J j hμ)

@[simp] theorem normalizedBlockNormImageEquiv_coe
    (hμ : L.normImageDefect D i = 2) (x : (M).NormImage D 0) :
    (normalizedBlockNormImageEquiv D J j hμ x : Eᵢ) =
      normalizedBlockPairingEquiv D J j (x : E₀) :=
  rfl

/-- Pairing matrices in the same transported basis agree entry by entry. -/
theorem normImage_toMatrix_normalizedBlock
    (hμ : L.normImageDefect D i = 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : Module.Basis ι κ ((M).NormImage D 0)) :
    LinearMap.BilinForm.toMatrix (basis.map (normalizedBlockNormImageEquiv D J j hμ))
      (L.normImagePairing D i) =
    LinearMap.BilinForm.toMatrix basis ((M).normImagePairing D 0) := by
  ext a b
  simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply]
  exact normalizedBlockPairingEquiv_pairing D J j (basis a) (basis b)

/-- In the strict low-norm branch, every ambient norm-image class has a
representative in the occupied block. This is the restriction of the same
embedding on nondegenerate pairing quotients. -/
def normalizedBlockNormImageEquiv_of_strict_lowNorm
    (hi : ¬ L.VertexCondition D i)
    (hν : L.canonicalNormExponent π D.uniformizer_irreducible i < D.ramificationIndex + i)
    (hstrict : L.canonicalNormExponent π D.uniformizer_irreducible i <
      L.radicalNormExponent π D.uniformizer_irreducible i) :
    (M).NormImage D 0 ≃ₗ[κ] L.NormImage D i := by
  apply (normalizedBlockPairingEquiv D J j).ofSubmodules ((M).normImage D 0) (L.normImage D i)
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (mem_normImage_iff D (M) 0 x).mp hx
    change normalizedBlockPairingEquiv D J j ((X₀).mkQ u) ∈ L.normImage D i
    rw [normalizedBlockPairingEquiv_mk]
    exact (mem_normImage_iff D L i _).mpr
      ⟨e u.val, (block_norm_mem D J j u.val).mpr hu, rfl⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := (mem_normImage_iff D L i z).mp hz
    obtain ⟨b, hb⟩ := J.block_norm_representative D j hν hstrict
      (J.strict_block_weight D j hi hν) ⟨u.val, hu⟩
    have hbn : b.val ∈ (M).normLattice π 0 :=
      (block_norm_mem D J j b.val).mp (J.blockNormEmbedding D j b).property
    let w : (M).pairingLattice π 0 := ⟨b.val, hbn.1⟩
    refine ⟨(X₀).mkQ w, (mem_normImage_iff D (M) 0 _).mpr ⟨w, hbn, rfl⟩, ?_⟩
    change normalizedBlockPairingEquiv D J j ((X₀).mkQ w) = (Xᵢ).mkQ u
    rw [normalizedBlockPairingEquiv_mk]
    symm
    exact (Submodule.Quotient.eq Xᵢ).mpr hb

/-- The norm-image quadratic form uses the same normalized value
before and after transporting a representative from the occupied block. -/
theorem normalizedBlockNormImageEquiv_quadratic_of_strict_lowNorm
    (hi : ¬ L.VertexCondition D i)
    (hν : L.canonicalNormExponent π D.uniformizer_irreducible i < D.ramificationIndex + i)
    (hstrict : L.canonicalNormExponent π D.uniformizer_irreducible i <
      L.radicalNormExponent π D.uniformizer_irreducible i)
    (hi₀ : ¬ (M).VertexCondition D 0) (x : (M).NormImage D 0) :
    L.normImageQuadratic D i hi
      (normalizedBlockNormImageEquiv_of_strict_lowNorm D J j hi hν hstrict x) =
      (M).normImageQuadratic D 0 hi₀ x := by
  obtain ⟨x, rfl⟩ := ((M).normImageEquiv D 0).surjective x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective ((M).radicalNormIntersection D 0) x
  let b : L.normLattice π i :=
    ⟨(e u.val).val, (block_norm_mem D J j u.val).mpr u.property⟩
  have hmap :
      normalizedBlockNormImageEquiv_of_strict_lowNorm D J j hi hν hstrict
        ((M).normImageEquiv D 0 (Submodule.Quotient.mk u)) =
        L.normImageEquiv D i (Submodule.Quotient.mk b) := by
    apply Subtype.ext
    change normalizedBlockPairingEquiv D J j ((X₀).mkQ ⟨u.val, u.property.1⟩) =
      (Xᵢ).mkQ (e u.val)
    exact normalizedBlockPairingEquiv_mk D J j ⟨u.val, u.property.1⟩
  rw [hmap, L.normImageQuadratic_equiv, (M).normImageQuadratic_equiv,
    L.noVertexQuadratic_mk, (M).noVertexQuadratic_mk]
  congr 1
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0) (pow_ne_zero i hπ))
  rw [L.integralQValue_spec]
  change L.Q (J.decomposition.embedding j u.val) = _
  rw [J.normalizedBlock_norm hπ j u.val]
  have hu := (M).integralQValue_spec π 0 u
  simp only [pow_zero, mul_one] at hu
  rw [← hu]
  ring

end LocalDensityMass.BasedLattice.JordanAssembly
