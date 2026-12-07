import LocalDensityMass.Lattice.OddQuotientJordanPairing
import LocalDensityMass.Invariants.QuadraticParity

/-! Transport of the polar radical on the occupied norm image. -/

noncomputable section
namespace LocalDensityMass.BasedLattice.JordanAssembly

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    {n : ℕ} {L : BasedLattice A F n} (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (j : J.index)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "i" => J.scale j
local notation "hπ₀" => D.uniformizer_irreducible.ne_zero
local notation "M" => J.normalizedBlock hπ₀ j

local instance occupiedPairingModule {m : ℕ} (K : BasedLattice A F m) (s : ℕ) :
    Module κ (K.PairingNondegenerateQuotient π s) :=
  K.pairingNondegenerateModule π s D.reduction D.reduction_kernel D.reduction_surjective

/-- The occupied block equivalence carries the whole polar kernel onto the
ambient polar kernel. -/
theorem normalizedBlockNormImageEquiv_map_polarRadical
    (hi : ¬ L.VertexCondition D i)
    (hν : L.canonicalNormExponent π hπ i < D.ramificationIndex + i)
    (hstrict : L.canonicalNormExponent π hπ i < L.radicalNormExponent π hπ i)
    (hi₀ : ¬ (M).VertexCondition D 0) :
    (Quadratic.polarRadical ((M).normImageQuadratic D 0 hi₀)).map
      (normalizedBlockNormImageEquiv_of_strict_lowNorm D J j hi hν hstrict).toLinearMap =
      Quadratic.polarRadical (L.normImageQuadratic D i hi) := by
  let e : (M).NormImage D 0 ≃ₗ[κ] L.NormImage D i :=
    normalizedBlockNormImageEquiv_of_strict_lowNorm D J j hi hν hstrict
  let q₀ : QuadraticForm κ ((M).NormImage D 0) := (M).normImageQuadratic D 0 hi₀
  let qᵢ : QuadraticForm κ (L.NormImage D i) := L.normImageQuadratic D i hi
  have hvalue (x : (M).NormImage D 0) : qᵢ (e x) = q₀ x :=
    normalizedBlockNormImageEquiv_quadratic_of_strict_lowNorm D J j hi hν hstrict hi₀ x
  change (Quadratic.polarRadical q₀).map e.toLinearMap = Quadratic.polarRadical qᵢ
  have hpolar (x y : (M).NormImage D 0) :
      qᵢ.polarBilin (e x) (e y) = q₀.polarBilin x y := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add e, hvalue]
  have hmem (x : (M).NormImage D 0) :
      e x ∈ Quadratic.polarRadical qᵢ ↔ x ∈ Quadratic.polarRadical q₀ := by
    change e x ∈ LinearMap.ker qᵢ.polarBilin ↔ x ∈ LinearMap.ker q₀.polarBilin
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro y
      exact (hpolar x y).symm.trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (e y))
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := e.surjective z
      exact (hpolar x y).trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y)
  apply Submodule.ext
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  constructor
  · rintro ⟨y, hy, he⟩
    exact (hmem x).mpr (e.injective he ▸ hy)
  · intro hx
    exact ⟨x, (hmem x).mp hx, rfl⟩

/-- The polar radical has the same dimension and admits a nonzero
quadratic value exactly when the normalized polar radical does. -/
theorem occupied_polarRadical_finrank_and_nonzero_iff
    (hi : ¬ L.VertexCondition D i)
    (hν : L.canonicalNormExponent π hπ i < D.ramificationIndex + i)
    (hstrict : L.canonicalNormExponent π hπ i < L.radicalNormExponent π hπ i)
    (hi₀ : ¬ (M).VertexCondition D 0) :
    let q₀ := (M).normImageQuadratic D 0 hi₀
    let qᵢ := L.normImageQuadratic D i hi
    Module.finrank κ (Quadratic.polarRadical qᵢ) =
      Module.finrank κ (Quadratic.polarRadical q₀) ∧
    ((∃ z ∈ Quadratic.polarRadical qᵢ, qᵢ z ≠ 0) ↔
      ∃ z ∈ Quadratic.polarRadical q₀, q₀ z ≠ 0) := by
  let e : (M).NormImage D 0 ≃ₗ[κ] L.NormImage D i :=
    normalizedBlockNormImageEquiv_of_strict_lowNorm D J j hi hν hstrict
  let q₀ : QuadraticForm κ ((M).NormImage D 0) := (M).normImageQuadratic D 0 hi₀
  let qᵢ : QuadraticForm κ (L.NormImage D i) := L.normImageQuadratic D i hi
  have hvalue (x : (M).NormImage D 0) : qᵢ (e x) = q₀ x :=
    normalizedBlockNormImageEquiv_quadratic_of_strict_lowNorm D J j hi hν hstrict hi₀ x
  change Module.finrank κ (Quadratic.polarRadical qᵢ) =
      Module.finrank κ (Quadratic.polarRadical q₀) ∧
    ((∃ z ∈ Quadratic.polarRadical qᵢ, qᵢ z ≠ 0) ↔
      ∃ z ∈ Quadratic.polarRadical q₀, q₀ z ≠ 0)
  have hmap : (Quadratic.polarRadical q₀).map e.toLinearMap = Quadratic.polarRadical qᵢ :=
    normalizedBlockNormImageEquiv_map_polarRadical D J j hi hν hstrict hi₀
  refine ⟨(e.ofSubmodules _ _ hmap).finrank_eq.symm, ?_⟩
  rw [← hmap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, hx, fun hz => hn ((hvalue x).trans hz)⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, fun hz => hn ((hvalue x).symm.trans hz)⟩

end LocalDensityMass.BasedLattice.JordanAssembly
