import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalDecomposition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Integral splitting of a modular block whose scale divides all
ambient pairings. This constructs the orthogonal projection and complement;
it does not assert existence of a minimal-scale pivot or a Jordan splitting. -/
noncomputable section
namespace LocalDensityMass

/-- Divide a coordinate-valued linear map by a nonzero common divisor.
Linearity is derived by cancellation, rather than requested as quotient data. -/
def divideLinearMap {A : Type*} [CommRing A] [IsDomain A] {n r : ℕ}
    (f : (Fin n → A) →ₗ[A] (Fin r → A)) (d : A) (hd : d ≠ 0)
    (hf : ∀ x j, d ∣ f x j) : (Fin n → A) →ₗ[A] (Fin r → A) where
  toFun x j := Classical.choose (hf x j)
  map_add' x y := by
    ext j
    apply mul_left_cancel₀ hd
    rw [← Classical.choose_spec (hf (x+y) j)]
    change f (x+y) j = d * (Classical.choose (hf x j) + Classical.choose (hf y j))
    rw [mul_add, ← Classical.choose_spec (hf x j), ← Classical.choose_spec (hf y j)]
    simp
  map_smul' a x := by
    ext j
    apply mul_left_cancel₀ hd
    rw [← Classical.choose_spec (hf (a • x) j)]
    change f (a • x) j = d * (a * Classical.choose (hf x j))
    rw [mul_left_comm, ← Classical.choose_spec (hf x j)]
    simp

theorem divideLinearMap_spec {A : Type*} [CommRing A] [IsDomain A] {n r : ℕ}
    (f : (Fin n → A) →ₗ[A] (Fin r → A)) (d : A) (hd : d ≠ 0)
    (hf : ∀ x j, d ∣ f x j) (x : Fin n → A) :
    d • divideLinearMap f d hd hf x = f x := by
  ext j
  exact (Classical.choose_spec (hf x j)).symm

namespace BasedLattice
open scoped Matrix
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n r : ℕ}
variable (L : BasedLattice A F n) (M : BasedLattice A F r)

/-- H pairings against the embedded coordinate basis. -/
def blockPairings (e : (Fin r → A) →ₗ[A] (Fin n → A)) :
    (Fin n → A) →ₗ[A] (Fin r → A) :=
  LinearMap.pi (fun j => L.h (e (Pi.single j 1)))

theorem blockPairings_embedding (e : (Fin r → A) →ₗ[A] (Fin n → A))
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) (u : Fin r → A) :
    L.blockPairings e (e u) = M.gram *ᵥ u := by
  ext j
  change L.h (e (Pi.single j 1)) (e u) = _
  rw [hrest]
  simp [h, Matrix.toBilin'_apply']

theorem blockPairings_eq_zero_iff (e : (Fin r → A) →ₗ[A] (Fin n → A))
    (x : Fin n → A) : L.blockPairings e x = 0 ↔ ∀ u, L.h (e u) x = 0 := by
  constructor
  · intro hx u
    rw [← LinearMap.sum_single_apply (fun _ : Fin r => A) u, map_sum, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hj : L.h (e (Pi.single j 1)) x = 0 := congrFun hx j
    have hs : (Pi.single j (u j) : Fin r → A) = u j • (Pi.single j 1 : Fin r → A) := by
      ext k; by_cases hk : k=j <;> simp [Pi.single_apply,hk]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, hj, smul_zero]
  · intro hx
    ext j
    exact hx (Pi.single j 1)

variable {L M} {π : A} {s : ℕ}

/-- All embedded coordinate pairings have the block scale as common divisor.
At the ambient minimum scale this follows from the ambient scale ideal. -/
def BlockScaleDivides (L : BasedLattice A F n)
    (e : (Fin r → A) →ₗ[A] (Fin n → A)) (π : A) (s : ℕ) : Prop :=
  ∀ x j, π^s ∣ L.blockPairings e x j

namespace ScaledUnimodularGram
variable (P : M.ScaledUnimodularGram π s)
variable (e : (Fin r → A) →ₗ[A] (Fin n → A)) (hπ : π ≠ 0)
variable (hscale : L.BlockScaleDivides e π s)

/-- Integral coordinates of the orthogonal projection onto the block. -/
def blockProjection : (Fin n → A) →ₗ[A] (Fin r → A) :=
  P.inverse.mulVecLin.comp
    (divideLinearMap (L.blockPairings e) (π^s) (pow_ne_zero _ hπ) hscale)

theorem primitive_mul_projection (x : Fin n → A) :
    P.primitive *ᵥ P.blockProjection e hπ hscale x =
      divideLinearMap (L.blockPairings e) (π^s) (pow_ne_zero _ hπ) hscale x := by
  change P.primitive *ᵥ (P.inverse *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp P.inverse_mul, Matrix.one_mulVec]

theorem blockProjection_embedding
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) (u : Fin r → A) :
    P.blockProjection e hπ hscale (e u) = u := by
  have he : divideLinearMap (L.blockPairings e) (π^s) (pow_ne_zero _ hπ) hscale (e u) =
      P.primitive *ᵥ u := by
    ext j
    apply mul_left_cancel₀ (pow_ne_zero s hπ)
    have hd := congrFun (divideLinearMap_spec (L.blockPairings e) (π^s)
      (pow_ne_zero _ hπ) hscale (e u)) j
    rw [L.blockPairings_embedding M e hrest, P.factorization, Matrix.smul_mulVec] at hd
    exact hd
  change P.inverse *ᵥ _ = u
  rw [he, Matrix.mulVec_mulVec, P.inverse_mul, Matrix.one_mulVec]

include P hπ hscale in
theorem embedding_injective
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) : Function.Injective e := by
  intro u v huv
  have := congrArg (P.blockProjection e hπ hscale) huv
  simpa only [P.blockProjection_embedding e hπ hscale hrest] using this

/-- The complement is the kernel of the constructed integral projection. -/
def blockComplement : Submodule A (Fin n → A) :=
  LinearMap.ker (P.blockProjection e hπ hscale)

theorem mem_blockComplement (x : Fin n → A) :
    x ∈ P.blockComplement e hπ hscale ↔ ∀ u, L.h (e u) x = 0 := by
  rw [← L.blockPairings_eq_zero_iff e x]
  change P.blockProjection e hπ hscale x = 0 ↔ L.blockPairings e x = 0
  constructor
  · intro hx
    have hp := P.primitive_mul_projection e hπ hscale x
    rw [hx, Matrix.mulVec_zero] at hp
    have hd := divideLinearMap_spec (L.blockPairings e) (π^s)
      (pow_ne_zero _ hπ) hscale x
    rw [← hp, smul_zero] at hd
    exact hd.symm
  · intro hx
    have hd := divideLinearMap_spec (L.blockPairings e) (π^s)
      (pow_ne_zero _ hπ) hscale x
    have hz : divideLinearMap (L.blockPairings e) (π^s) (pow_ne_zero _ hπ) hscale x = 0 := by
      ext j
      apply mul_left_cancel₀ (pow_ne_zero s hπ)
      simpa [hx] using congrFun hd j
    change P.inverse *ᵥ _ = 0
    rw [hz, Matrix.mulVec_zero]

/-- The integral orthogonal remainder. -/
def blockRemainder
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    (Fin n → A) →ₗ[A] P.blockComplement e hπ hscale :=
  (LinearMap.id - e.comp (P.blockProjection e hπ hscale)).codRestrict _ (by
    intro x
    change P.blockProjection e hπ hscale (x - e (P.blockProjection e hπ hscale x)) = 0
    rw [map_sub, P.blockProjection_embedding e hπ hscale hrest, sub_self])

/-- An integral orthogonal splitting, with projection and complement
constructed from restricted modular Gram data and ambient divisibility. -/
def blockSplitting
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    ((Fin r → A) × P.blockComplement e hπ hscale) ≃ₗ[A] (Fin n → A) where
  toFun z := e z.1 + z.2
  invFun x := (P.blockProjection e hπ hscale x, P.blockRemainder e hπ hscale hrest x)
  left_inv z := by
    apply Prod.ext
    · change P.blockProjection e hπ hscale (e z.1 + z.2) = z.1
      rw [map_add, P.blockProjection_embedding e hπ hscale hrest]
      have hz : P.blockProjection e hπ hscale z.2 = 0 := z.2.property
      rw [hz, add_zero]
    · apply Subtype.ext
      change e z.1 + (z.2 : Fin n → A) - e (P.blockProjection e hπ hscale (e z.1 + z.2)) = z.2
      rw [map_add, P.blockProjection_embedding e hπ hscale hrest]
      have hz : P.blockProjection e hπ hscale z.2 = 0 := z.2.property
      rw [hz, add_zero]
      abel
  right_inv x := by
    change e (P.blockProjection e hπ hscale x) + (x - e (P.blockProjection e hπ hscale x)) = x
    abel
  map_add' z w := by simp; abel
  map_smul' a z := by simp [smul_add]

/-- The embedded modular block and constructed complement form an internal sum. -/
theorem block_isCompl
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    IsCompl (LinearMap.range e) (P.blockComplement e hπ hscale) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro x ⟨u,rfl⟩ hx
    have hu : u = 0 := by
      have hp : P.blockProjection e hπ hscale (e u) = 0 := hx
      rwa [P.blockProjection_embedding e hπ hscale hrest] at hp
    simp [hu]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx := (P.blockSplitting e hπ hscale hrest).apply_symm_apply x
    rw [← hx]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (P.blockRemainder e hπ hscale hrest x).property

/-- The h, and consequently Q, split along these integral coordinates. -/
theorem blockSplitting_pairing
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v)
    (z w : (Fin r → A) × P.blockComplement e hπ hscale) :
    L.h (P.blockSplitting e hπ hscale hrest z)
      (P.blockSplitting e hπ hscale hrest w) =
      M.h z.1 w.1 + L.h z.2 w.2 := by
  change L.h (e z.1 + z.2) (e w.1 + w.2) = _
  simp only [map_add, LinearMap.add_apply]
  rw [hrest]
  have hz := (P.mem_blockComplement e hπ hscale z.2).mp z.2.property w.1
  have hw := (P.mem_blockComplement e hπ hscale w.2).mp w.2.property z.1
  rw [hw, L.h_symmetric.eq z.2 (e w.1), hz]
  simp

/-- Integral basis on the embedded block, derived from injection. -/
def embeddedBlockBasis
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    Module.Basis (Fin r) A (LinearMap.range e) :=
  (Pi.basisFun A (Fin r)).map
    (LinearEquiv.ofInjective e (P.embedding_injective e hπ hscale hrest))

/-- The restricted bilinear form on the integral complement. -/
def blockComplementPairing :
    LinearMap.BilinForm A (P.blockComplement e hπ hscale) :=
  L.h.comp (P.blockComplement e hπ hscale).subtype
    (P.blockComplement e hπ hscale).subtype

/-- Nondegeneracy survives splitting, including a zero complement. -/
theorem blockComplement_nondegenerate
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    (P.blockComplementPairing e hπ hscale).Nondegenerate := by
  have hL : L.h.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ L.gram_det_ne_zero
  have hl : (P.blockComplementPairing e hπ hscale).SeparatingLeft := by
    intro z hz
    apply Subtype.ext
    apply hL.1
    intro y
    have hy : y = e (P.blockProjection e hπ hscale y) +
        (P.blockRemainder e hπ hscale hrest y : Fin n → A) := by
      change y = e (P.blockProjection e hπ hscale y) +
        (y - e (P.blockProjection e hπ hscale y))
      abel
    rw [hy, map_add, L.h_symmetric.eq z (e (P.blockProjection e hπ hscale y))]
    rw [(P.mem_blockComplement e hπ hscale z).mp z.property]
    have hzero := hz (P.blockRemainder e hπ hscale hrest y)
    change L.h (z : Fin n → A)
      (P.blockRemainder e hπ hscale hrest y : Fin n → A) = 0 at hzero
    simpa only [zero_add] using hzero
  refine ⟨hl, ?_⟩
  intro z hz
  apply hl
  intro w
  change L.h z w = 0
  rw [L.h_symmetric.eq]
  exact hz w

/-- The complement retains the ambient lower scale bound for the next pivot. -/
theorem blockComplement_scale_le
    (hambient : L.scaleIdeal ⊤ ≤ Ideal.span {π^s}) :
    L.scaleIdeal (P.blockComplement e hπ hscale) ≤ Ideal.span {π^s} :=
  (L.scaleIdeal_mono le_top).trans hambient

variable [IsDiscreteValuationRing A]

/-- The complement has a finite integral basis, allowing rank-zero complements. -/
def blockComplementBasis :
    Module.Basis (Fin (Module.finrank A (P.blockComplement e hπ hscale))) A
      (P.blockComplement e hπ hscale) := Module.finBasis A _

/-- Integral ranks add, providing the induction measure for modular splitting. -/
theorem blockComplement_rank
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    r + Module.finrank A (P.blockComplement e hπ hscale) = n := by
  have h := (P.blockSplitting e hπ hscale hrest).finrank_eq
  simpa using h

/-- A positive-rank block leaves a strictly smaller complement. -/
theorem blockComplement_rank_lt
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v) :
    Module.finrank A (P.blockComplement e hπ hscale) < n := by
  have h := P.blockComplement_rank e hπ hscale hrest
  have hr := M.rank_pos
  omega

/-- If the complement is nonzero, its constructed basis gives a new based
lattice with the restricted h and nonzero generic determinant. -/
def complementLattice
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v)
    (hpos : 0 < Module.finrank A (P.blockComplement e hπ hscale)) :
    BasedLattice A F (Module.finrank A (P.blockComplement e hπ hscale)) where
  rank_pos := hpos
  gram := LinearMap.BilinForm.toMatrix (P.blockComplementBasis e hπ hscale)
    (P.blockComplementPairing e hπ hscale)
  gram_symmetric := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact L.h_symmetric.eq _ _
  generic_det_ne_zero := by
    change ((algebraMap A F).mapMatrix
      (LinearMap.BilinForm.toMatrix (P.blockComplementBasis e hπ hscale)
        (P.blockComplementPairing e hπ hscale))).det ≠ 0
    rw [← RingHom.map_det]
    have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (P.blockComplementBasis e hπ hscale)).mp
      (P.blockComplement_nondegenerate e hπ hscale hrest)
    intro hz
    exact hdet ((IsFractionRing.injective A F) (by simpa only [map_zero] using hz))

/-- The new complement matrix retains exactly the restricted pairing. -/
theorem complementLattice_pairing
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v)
    (hpos : 0 < Module.finrank A (P.blockComplement e hπ hscale))
    (x y : Fin (Module.finrank A (P.blockComplement e hπ hscale)) → A) :
    (P.complementLattice e hπ hscale hrest hpos).h x y =
      L.h ((P.blockComplementBasis e hπ hscale).equivFun.symm x)
        ((P.blockComplementBasis e hπ hscale).equivFun.symm y) := by
  change ((LinearMap.BilinForm.toMatrix (P.blockComplementBasis e hπ hscale)
    (P.blockComplementPairing e hπ hscale)).toBilin' x) y = _
  rw [Matrix.toBilin'_apply']
  exact LinearMap.BilinForm.dotProduct_toMatrix_mulVec
    (P.blockComplementBasis e hπ hscale) (P.blockComplementPairing e hπ hscale) x y

end ScaledUnimodularGram

/-- Ambient scale containment supplies the divisibility used by the projection. -/
theorem blockScaleDivides_of_scaleIdeal
    (L : BasedLattice A F n) (e : (Fin r → A) →ₗ[A] (Fin n → A))
    (hscale : L.scaleIdeal ⊤ ≤ Ideal.span {π^s}) : L.BlockScaleDivides e π s := by
  intro x j
  apply Ideal.mem_span_singleton.mp
  exact hscale (L.pairing_mem_scaleIdeal ⊤ ⟨e (Pi.single j 1), by simp⟩ ⟨x, by simp⟩)

/-- Source dual-defined modularity splits off an embedded block at the
ambient minimum scale. The inverse, projection, complement and coordinates
are derived, rather than supplied as splitting data. -/
def IsModular.integralSplitting (hM : M.IsModular π s) (hπ : π ≠ 0)
    (e : (Fin r → A) →ₗ[A] (Fin n → A))
    (hrest : ∀ u v, L.h (e u) (e v) = M.h u v)
    (hscale : L.scaleIdeal ⊤ ≤ Ideal.span {π^s}) :
    ((Fin r → A) × (hM.presentation hπ).blockComplement e hπ
      (L.blockScaleDivides_of_scaleIdeal e hscale)) ≃ₗ[A] (Fin n → A) :=
  (hM.presentation hπ).blockSplitting e hπ
    (L.blockScaleDivides_of_scaleIdeal e hscale) hrest

end BasedLattice
end LocalDensityMass
