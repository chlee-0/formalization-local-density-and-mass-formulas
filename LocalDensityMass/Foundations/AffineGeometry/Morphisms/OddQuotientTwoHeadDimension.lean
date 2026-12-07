import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOccupiedTwoHead
import LocalDensityMass.Geometry.Residual.ResidualPolarRank

/-! The even-rank, two-head dimension row by the trailing pairing. -/

noncomputable section
open Classical
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "hπ₀" => D.uniformizer_irreducible.ne_zero

local instance dimensionPairingModule (i : ℕ) : Module κ
    (L.PairingNondegenerateQuotient π i) :=
  L.pairingNondegenerateModule π i D.reduction D.reduction_kernel D.reduction_surjective
local instance dimensionResidualModule (i : ℕ) : Module κ (L.Residual D i) :=
  L.residualModule D i

namespace JordanAssembly

variable {L} (J : L.JordanAssembly D.uniformizer) (j : J.index)
local notation "i" => J.scale j

/-- At codimension two the ambient polar kernel is zero at the
signed-defect threshold, and otherwise has dimension two. The vertex adds
one to the rank of this same pairing. -/
theorem occupied_twoHead_residualDimension
    (hμ : L.normImageDefect D i = 2) (hn : Even (J.rank j)) :
    L.residualDimension D i = L.jordanRank D i +
      2 * (if J.determinantDefect D i =
        ((L.canonicalNormExponent π hπ i + L.canonicalWeightExponent π hπ i - 2 * i : ℕ) : ℕ∞)
        then 1 else 0) - 3 := by
  let E := L.PairingNondegenerateQuotient π i
  let W : Submodule κ E := L.normImage D i
  let B : LinearMap.BilinForm κ E := L.pairingNondegenerateForm π i D.reduction
    D.reduction_kernel D.reduction_surjective hπ₀
  let C := L.normImagePairing D i
  let R := C.ker
  let := L.pairingNondegenerate_finiteDimensional i D
  let := L.residual_finiteDimensional D i
  have hB : B.Nondegenerate := L.pairingNondegenerateForm_nondegenerate π i D.reduction
    D.reduction_kernel D.reduction_surjective hπ₀
  have hsymm : B.IsSymm := L.quotientPairing_symmetric π i D.reduction
    D.reduction_kernel D.reduction_surjective hπ₀ _ le_rfl _
  have hC : C.IsSymm := ⟨fun x y => hsymm.eq x.val y.val⟩
  let f : R →ₗ[κ] B.orthogonal W := {
    toFun x := ⟨x.val.val, by
      intro y hy
      change B y x.val.val = 0
      rw [hsymm.eq y x.val.val]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) (⟨y, hy⟩ : W)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hf : Function.Injective f := by
    intro x y h
    have hval : x.val.val = y.val.val :=
      congrArg (fun z : B.orthogonal W => z.val) h
    exact Subtype.ext (Subtype.ext hval)
  have horth : Module.finrank κ (B.orthogonal W) = 2 := by
    have h := B.finrank_orthogonal hB W
    have hW := W.finrank_quotient_add_finrank
    change Module.finrank κ (E ⧸ W) + Module.finrank κ W = Module.finrank κ E at hW
    have hcodim : Module.finrank κ (E ⧸ W) = 2 :=
      (L.normImageDefect_eq_codim D i).symm.trans hμ
    omega
  have hrad := LinearMap.finrank_le_finrank_of_injective hf
  rw [horth] at hrad
  have hsumW := W.finrank_quotient_add_finrank
  change Module.finrank κ (E ⧸ W) + Module.finrank κ W = Module.finrank κ E at hsumW
  have hcodim : Module.finrank κ (E ⧸ W) = 2 :=
    (L.normImageDefect_eq_codim D i).symm.trans hμ
  rw [hcodim, L.canonicalPairingQuotient_finrank i D] at hsumW
  have hsumR := R.finrank_quotient_add_finrank
  change Module.finrank κ (W ⧸ R) + Module.finrank κ R = Module.finrank κ W at hsumR
  let q := L.residualQuadratic D i
  let P := q.polarBilin.ker
  obtain ⟨U, hU⟩ := P.exists_isCompl
  have hEvenU : Even (Module.finrank κ U) :=
    Alternating.even_finrank_of_isCompl_ker (Quadratic.polar_isAlt q) hU.symm
  have hsumPU := Submodule.finrank_add_eq_of_isCompl hU
  change Module.finrank κ P + Module.finrank κ U = Module.finrank κ (L.Residual D i) at hsumPU
  have hsumP := P.finrank_quotient_add_finrank
  change Module.finrank κ (L.Residual D i ⧸ P) + Module.finrank κ P =
    Module.finrank κ (L.Residual D i) at hsumP
  have hquot : Module.finrank κ (L.Residual D i ⧸ P) =
      Module.finrank κ (W ⧸ R) := (L.residualPolarQuotientEquivNormImage D i).finrank_eq
  have hleP : Module.finrank κ P ≤ 1 :=
    Quadratic.polarRadical_finrank_le_one q (L.residual_quadratic_radical_eq_bot D i)
  have hOdd : Odd (Module.finrank κ (L.Residual D i)) :=
    L.vertexCondition_residualDimension_odd D i (L.normImageDefect_eq_two_vertexCondition D i hμ)
  obtain ⟨u, hu⟩ := hEvenU
  obtain ⟨v, hv⟩ := hOdd
  obtain ⟨w, hw⟩ : Even (L.jordanRank D i) := (L.jordanRank_eq_block D J j).symm ▸ hn
  change L.residualDimension D i = _
  have hdim : Module.finrank κ (L.Residual D i) = L.residualDimension D i := rfl
  have hcriterion := J.occupied_twoHead_defect_iff_normImage_nondegenerate D j hμ hn
  have hker : C.Nondegenerate ↔ R = ⊥ :=
    hC.isRefl.nondegenerate_iff_separatingLeft.trans LinearMap.separatingLeft_iff_ker_eq_bot
  split_ifs with hd
  · have hz : Module.finrank κ R = 0 :=
      Submodule.finrank_eq_zero.mpr (hker.mp (hcriterion.mp hd))
    omega
  · have hz : Module.finrank κ R ≠ 0 := by
      intro hz
      exact hd (hcriterion.mpr (hker.mpr (Submodule.finrank_eq_zero.mp hz)))
    omega

end JordanAssembly

/-- The revised Proposition 7.3 even row at the canonical index. -/
theorem residualDimension_evenRow_of_normImageDefect_two_principalMinor
    (i : ℕ) (hμ : L.normImageDefect D i = 2) (hn : Even (L.jordanRank D i)) :
    L.residualDimension D i = L.jordanRank D i +
      2 * (if L.jordanDeterminantDefect D i =
        ((L.canonicalNormExponent π hπ i + L.canonicalWeightExponent π hπ i - 2 * i : ℕ) : ℕ∞)
        then 1 else 0) - 3 := by
  let J := L.jordanAssembly π hπ
  have hbound := L.normImageDefect_le_rank D i
  have hocc : i ∈ L.jordanScales D := (L.mem_jordanScales D i).mpr (by omega)
  rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hocc
  change L.residualDimension D (J.scale j) = L.jordanRank D (J.scale j) + 2 *
    (if J.determinantDefect D (J.scale j) =
      ((L.canonicalNormExponent π hπ (J.scale j) +
        L.canonicalWeightExponent π hπ (J.scale j) - 2 * J.scale j : ℕ) : ℕ∞)
    then 1 else 0) - 3
  exact J.occupied_twoHead_residualDimension D j hμ ((L.jordanRank_eq_block D J j) ▸ hn)

end LocalDensityMass.BasedLattice
