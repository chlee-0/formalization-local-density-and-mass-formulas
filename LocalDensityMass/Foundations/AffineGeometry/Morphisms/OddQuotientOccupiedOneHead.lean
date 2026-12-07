import LocalDensityMass.Foundations.OrthogonalGroups.OddQuotientOccupiedPolarRadical
import LocalDensityMass.Invariants.OddQuotientOneHeadDefect

/-! The one-head determinant criterion and dimension row on the occupied scale. -/

noncomputable section
open Classical
namespace LocalDensityMass.BasedLattice.JordanAssembly

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    {n : ℕ} {L : BasedLattice A F n} (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (j : J.index)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "hπ₀" => D.uniformizer_irreducible.ne_zero
local notation "e" => D.ramificationIndex
local notation "i" => J.scale j
local notation "M" => J.normalizedBlock hπ₀ j
local notation "ν" => L.canonicalNormExponent π hπ i

local instance oneHeadPairingModule {m : ℕ} (K : BasedLattice A F m) (s : ℕ) :
    Module κ (K.PairingNondegenerateQuotient π s) :=
  K.pairingNondegenerateModule π s D.reduction D.reduction_kernel D.reduction_surjective

private theorem normalized_even_oneHead {r : ℕ} (K : BasedLattice A F r)
    (hM : K.IsModular π 0) (hn : Even r)
    (hν : K.canonicalNormExponent π hπ 0 < e)
    (hω : K.canonicalWeightExponent π hπ 0 = e)
    (ho : (e - K.canonicalNormExponent π hπ 0) % 2 = 1) :
    let Q := K.normImageQuadratic D 0 (K.unimodular_noVertex D hM hω ho)
    let R := Quadratic.polarRadical Q
    Module.finrank κ R = 1 ∧
      ((∃ z ∈ R, Q z ≠ 0) ↔
        QuadraticDefect.exponent (A := A) π hπ
          ((-1 : F) ^ (r / 2) * (K.gram.map (algebraMap A F)).det) =
          ((e + K.canonicalNormExponent π hπ 0 : ℕ) : ℕ∞)) := by
  have hpos := K.rank_pos
  obtain ⟨m, hm, hmOdd⟩ : ∃ m, r = m + 2 ∧ Odd (m + 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨r - 2, by omega, ⟨k - 1, by omega⟩⟩
  subst r
  exact K.odd_quotientone_head_radical_nonzero_iff_signed_defect D hM hmOdd hν hω ho

/-- The signed-defect criterion on the polar radical at the occupied scale. -/
theorem occupied_oneHead_radical_nonzero_iff_signed_defect
    (hn : Even (J.rank j)) (hi : ¬ L.VertexCondition D i)
    (hν : ν < e + i)
    (hstrict : ν < L.radicalNormExponent π hπ i) :
    let Q := L.normImageQuadratic D i hi
    let R := Quadratic.polarRadical Q
    Module.finrank κ R = 1 ∧
      ((∃ z ∈ R, Q z ≠ 0) ↔ J.determinantDefect D i = ((e + ν - i : ℕ) : ℕ∞)) := by
  have hM := J.normalizedBlock_modular hπ₀ j
  have hω := J.normalizedConstituent_weightExponent D j hi hν
  have ho := J.normalizedConstituent_normGap_odd D j hi hν hstrict
  have hi₀ := (M).unimodular_noVertex D hM hω ho
  have hν₀ := J.normalizedConstituent_normExponent_lt D j hν hstrict
  have ⟨hdim, hvalue⟩ := normalized_even_oneHead D (M) hM hn hν₀ hω ho
  have ⟨hdimMap, hvalueMap⟩ :=
    J.occupied_polarRadical_finrank_and_nonzero_iff D j hi hν hstrict hi₀
  have hshift : e + ν - i = e + (M).canonicalNormExponent π hπ 0 := by
    have h := J.normalizedConstituent_normExponent_add D j hstrict
    omega
  refine ⟨hdimMap.trans hdim, hvalueMap.trans (hvalue.trans ?_)⟩
  rw [J.determinantDefect_scale D j, J.signedDetDefect_normalized D j hn, hshift]

/-- In the even-rank one-head branch the determinant threshold decides the
dimension of the residual space by quotienting its quadratic radical. -/
theorem occupied_oneHead_residualDimension
    (hn : Even (J.rank j)) (hi : ¬ L.VertexCondition D i)
    (hν : ν < e + i)
    (hstrict : ν < L.radicalNormExponent π hπ i) :
    L.residualDimension D i =
      2 * ((L.jordanRank D i - 1) / 2) +
        (if J.determinantDefect D i = ((e + ν - i : ℕ) : ℕ∞) then 1 else 0) := by
  let Q := L.normImageQuadratic D i hi
  let P := Quadratic.polarRadical Q
  let R := Quadratic.radical Q
  letI := L.normImage_finiteDimensional D i
  have hP : Module.finrank κ P = 1 := (J.occupied_oneHead_radical_nonzero_iff_signed_defect
    D j hn hi hν hstrict).1
  have hcriterion : (∃ z ∈ P, Q z ≠ 0) ↔
      J.determinantDefect D i = ((e + ν - i : ℕ) : ℕ∞) :=
    (J.occupied_oneHead_radical_nonzero_iff_signed_defect D j hn hi hν hstrict).2
  have hle : R ≤ P := fun _ hx => LinearMap.mem_ker.mpr (LinearMap.ext hx.2)
  have hocc : i ∈ L.jordanScales D := by
    rw [L.jordanScales_eq D J.toFiniteModularAssembly]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hW := L.strictNormImage_finrank_add_one D i hi hocc hν hstrict
  have hdim : L.residualDimension D i + Module.finrank κ R =
      Module.finrank κ (L.NormImage D i) := L.residualDimension_add_normImageRadical D i hi
  have hpos : 0 < L.jordanRank D i := by
    rw [L.jordanRank_eq_block D J j]
    exact (M).rank_pos
  have heven : Even (L.jordanRank D i) :=
    (L.jordanRank_eq_block D J j).symm ▸ hn
  obtain ⟨k, hk⟩ := heven
  split_ifs with hd
  · obtain ⟨z, hz, hQz⟩ := hcriterion.mpr hd
    have hneq : R ≠ P := by
      intro h
      have hzR : z ∈ R := h.symm ▸ hz
      exact hQz hzR.1
    have hR : Module.finrank κ R = 0 := by
      have hbound := Submodule.finrank_mono hle
      by_contra hnonzero
      exact hneq (Submodule.eq_of_le_of_finrank_le hle (by omega))
    omega
  · have hRP : R = P := by
      apply le_antisymm hle
      intro z hz
      have hQz : Q z = 0 := by
        by_contra hz'
        exact hd (hcriterion.mp ⟨z, hz, hz'⟩)
      exact ⟨hQz, fun y => LinearMap.congr_fun (LinearMap.mem_ker.mp hz) y⟩
    rw [hRP, hP] at hdim
    omega

end LocalDensityMass.BasedLattice.JordanAssembly
