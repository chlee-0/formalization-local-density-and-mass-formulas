import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Choose the complement and radical basis on the norm image. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

open scoped Matrix

private theorem exists_basis_of_odd_dim_and_small_kernel
    {k W : Type*} [Field k] [AddCommGroup W] [Module k W] {m : ℕ}
    (B : LinearMap.BilinForm k W) (b : Module.Basis (Fin m ⊕ Fin 1) k W)
    (hAlt : B.IsAlt) (hn : Odd (m + 1))
    (hRle : Module.finrank k (LinearMap.ker B) ≤ 1) :
    Module.finrank k (LinearMap.ker B) = 1 ∧
    ∃ d : Module.Basis (Fin m ⊕ Fin 1) k W,
      d (Sum.inr 0) ∈ LinearMap.ker B ∧ d (Sum.inr 0) ≠ 0 ∧
      let P := b.toMatrix d
      let C := Pᵀ * B.toMatrix b * P
      P.det ≠ 0 ∧ C.toBlocks₁₁.det ≠ 0 ∧ C.toBlocks₁₂ = 0 := by
  classical
  let R := LinearMap.ker B
  letI : Module.Finite k W := Module.Finite.of_basis b
  obtain ⟨U, hRU⟩ := R.exists_isCompl
  have hUR : IsCompl U (LinearMap.ker B) := hRU.symm
  have heven := Alternating.even_finrank_of_isCompl_ker hAlt hUR
  have hsum := Submodule.finrank_add_eq_of_isCompl hRU
  have hW : Module.finrank k W = m + 1 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  change Module.finrank k R ≤ 1 at hRle
  change Module.finrank k R + Module.finrank k U = Module.finrank k W at hsum
  have hR : Module.finrank k R = 1 := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨c, hc⟩ := heven
    rw [hW] at hsum
    omega
  have hU : Module.finrank k U = m := by omega
  let bu := Module.finBasisOfFinrankEq k ↥U hU
  let br := Module.finBasisOfFinrankEq k ↥R hR
  let d := (bu.prod br).map (Submodule.prodEquivOfIsCompl U R hRU.symm)
  have hleft (i : Fin m) : d (Sum.inl i) = (bu i : W) := by
    simp [d, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hright (j : Fin 1) : d (Sum.inr j) = (br j : W) := by
    simp [d, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hrad (j : Fin 1) : d (Sum.inr j) ∈ R := by
    rw [hright]
    exact (br j).property
  have hzero (j : Fin 1) (y : W) : B (d (Sum.inr j)) y = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp (hrad j)) y
  have hAltU : (B.restrict U).IsAlt := fun x => hAlt x.val
  have hnd : (B.restrict U).Nondegenerate := by
    apply hAltU.isRefl.nondegenerate_iff_separatingLeft.mpr
    rw [LinearMap.separatingLeft_iff_ker_eq_bot,
      LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hUR.codisjoint]
    · exact Submodule.disjoint_iff_comap_eq_bot.mp hUR.disjoint
    · intro x _ y hy
      exact hAlt.isRefl.eq_zero (LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x)
  refine ⟨hR, d, hrad 0, d.ne_zero _, ?_, ?_, ?_⟩
  · change (b.toMatrix d).det ≠ 0
    have h := Module.Basis.toMatrix_mul_toMatrix_flip b d
    exact (IsUnit.of_mul_eq_one (d.toMatrix b).det
      (by rw [← Matrix.det_mul, h, Matrix.det_one])).ne_zero
  · change ((b.toMatrix d)ᵀ * LinearMap.BilinForm.toMatrix b B *
        b.toMatrix d).toBlocks₁₁.det ≠ 0
    rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    have hblock : (LinearMap.BilinForm.toMatrix d B).toBlocks₁₁ =
        LinearMap.BilinForm.toMatrix bu (B.restrict U) := by
      ext i j
      simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, LinearMap.BilinForm.toMatrix_apply]
      change B (d (Sum.inl i)) (d (Sum.inl j)) = B (bu i) (bu j)
      rw [hleft, hleft]
    rw [hblock]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bu).mp hnd
  · change ((b.toMatrix d)ᵀ * LinearMap.BilinForm.toMatrix b B *
        b.toMatrix d).toBlocks₁₂ = 0
    rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      Matrix.zero_apply]
    exact hAlt.isRefl.eq_zero (hzero j _)

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {m : ℕ}
variable (L : BasedLattice A F (m + 2)) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local notation "W" => L.NormImage D 0
local instance residueRadicalBasisPairingModule : Module κ (L.PairingNondegenerateQuotient π 0) :=
  L.pairingNondegenerateModule π 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- In the even-rank one-head case the last vector of the chosen residue
basis generates the polar radical. Its matrix in the given tail
basis has the exact block conditions used by the integral lift. -/
theorem odd_quotientone_head_exists_residue_radical_basis
    (hM : L.IsModular π 0) (hn : Odd (m + 1))
    (hν : L.canonicalNormExponent π hπ 0 < e)
    (hω : L.canonicalWeightExponent π hπ 0 = e)
    (ho : (e - L.canonicalNormExponent π hπ 0) % 2 = 1)
    (b : Module.Basis (Fin m ⊕ Fin 1) κ W) :
    let Q := L.normImageQuadratic D 0 (L.unimodular_noVertex D hM hω ho)
    Module.finrank κ (Quadratic.polarRadical Q) = 1 ∧
    ∃ d : Module.Basis (Fin m ⊕ Fin 1) κ W,
      d (Sum.inr 0) ∈ Quadratic.polarRadical Q ∧ d (Sum.inr 0) ≠ 0 ∧
      let P := b.toMatrix d
      let C := Pᵀ * (L.normImagePairing D 0).toMatrix b * P
      P.det ≠ 0 ∧ C.toBlocks₁₁.det ≠ 0 ∧ C.toBlocks₁₂ = 0 := by
  classical
  let hi := L.unimodular_noVertex D hM hω ho
  let Q := L.normImageQuadratic D 0 hi
  have hocc : 0 ∈ L.jordanScales D := (L.mem_jordanScales D 0).mpr (by
    rw [hM.jordanRank L D]
    exact L.rank_pos)
  have hstrict : L.canonicalNormExponent π hπ 0 < L.radicalNormExponent π hπ 0 := by
    rw [L.unimodular_radicalNormExponent D hM]
    omega
  have hRle : Module.finrank κ (Quadratic.polarRadical Q) ≤ 1 :=
    L.strictNormImage_polarRadical_finrank_le_one D 0 hi hocc (by simpa using hν) hstrict
  have hB : L.normImagePairing D 0 = Q.polarBilin := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact L.normImagePairing_eq_polar D 0 hi x y
  change Module.finrank κ (Quadratic.polarRadical Q) = 1 ∧ _
  rw [hB]
  exact exists_basis_of_odd_dim_and_small_kernel Q.polarBilin b (Quadratic.polar_isAlt Q) hn hRle

end LocalDensityMass.BasedLattice
