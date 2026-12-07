import LocalDensityMass.Lattice.OddQuotientJordanPairing
import LocalDensityMass.Lattice.OddQuotientAdaptedTailBasis
import LocalDensityMass.Invariants.OddQuotientAdaptedDeterminant
import LocalDensityMass.Invariants.PrincipalMinorTwoHeadResidue

/-! The two-head signed-defect test on the norm image in Proposition 7.3. -/

noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {r : ℕ}
variable (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "hπ₀" => D.uniformizer_irreducible.ne_zero
local notation "e" => D.ramificationIndex

local instance twoHeadPairingModule {m : ℕ} (K : BasedLattice A F m) (i : ℕ) :
    Module κ (K.PairingNondegenerateQuotient π i) :=
  K.pairingNondegenerateModule π i D.reduction D.reduction_kernel D.reduction_surjective

private theorem addVal_eq_of_clipped_lt (x : A) (k : ℕ) (hk : k < e)
    (h : (min (IsDiscreteValuationRing.addVal A x) (e : ℕ∞)).toNat = k) :
    IsDiscreteValuationRing.addVal A x = (k : ℕ∞) := by
  have hfinite := ne_top_of_le_ne_top (ENat.natCast_ne_top e)
    (min_le_right (IsDiscreteValuationRing.addVal A x) (e : ℕ∞))
  have he := ENat.natCast_toNat hfinite
  rw [h] at he
  rcases le_total (IsDiscreteValuationRing.addVal A x) (e : ℕ∞) with hle | hge
  · rwa [min_eq_left hle, eq_comm] at he
  · rw [min_eq_right hge] at he
    exact (Nat.ne_of_lt hk (ENat.natCast_inj.mp he)).elim

/-- Lemma 7.2(b) applied to the adapted Gram and the normalized
norm image, including the empty tail in rank two. -/
theorem normalized_twoHead_defect_iff_normImage_nondegenerate
    (K : BasedLattice A F r) (hM : K.IsModular π 0) (hn : Even r)
    (hνω : K.canonicalNormExponent π hπ 0 < K.canonicalWeightExponent π hπ 0)
    (hω : K.canonicalWeightExponent π hπ 0 < e)
    (ho : (K.canonicalNormExponent π hπ 0 + K.canonicalWeightExponent π hπ 0) % 2 = 1) :
    QuadraticDefect.exponent (A := A) π hπ
        ((-1 : F) ^ (r / 2) * (K.gram.map (algebraMap A F)).det) =
      ((K.canonicalNormExponent π hπ 0 + K.canonicalWeightExponent π hπ 0 : ℕ) : ℕ∞) ↔
    (K.normImagePairing D 0).Nondegenerate := by
  have hpos := K.rank_pos
  obtain ⟨m, hm, hmOdd⟩ : ∃ m, r = m + 2 ∧ Odd (m + 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨r - 2, by omega, ⟨k - 1, by omega⟩⟩
  subst r
  let ν := K.canonicalNormExponent π hπ 0
  let ω := K.canonicalWeightExponent π hπ 0
  have hν : ν < e := lt_trans hνω hω
  have hμ : K.normImageDefect D 0 = 2 := by
    unfold normImageDefect
    rw [K.normCongruenceIndex_eq_formula D 0, K.unimodular_radicalNormExponent D hM,
      K.unimodular_radicalWeightExponent D hM]
    simp only [Nat.add_zero]
    change ((e - ν + 1) / 2 + (e - ω + 1) / 2) -
        ((e - (ν + 2) + 1) / 2) - ((e - (ω + 2) + 1) / 2) = 2
    omega
  obtain ⟨v, hv, hord⟩ := K.exists_normAdaptedBasis D 0
  obtain ⟨basis, _, hB⟩ :=
    K.normImage_exists_basis_adaptedTail_toMatrix D hM hμ v hv hord hν hω
  let G : Matrix (Fin (m + 2)) (Fin (m + 2)) A := fun a b => K.h (v a) (v b)
  have hsymm : G.IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    exact K.h_symmetric.eq _ _
  have hdiag (a : Fin (m + 2)) (h0 : a ≠ 0) (h1 : a ≠ 1) : (2 : A) ∣ G a a := by
    have htail : 2 ≤ a.val := by
      by_contra ht
      have hlt : a.val < 2 := by omega
      have ha : a.val = 0 ∨ a.val = 1 := by omega
      rcases ha with ha | ha
      · exact h0 (Fin.ext (by simpa using ha))
      · exact h1 (Fin.ext (by simpa using ha))
    change (2 : A) ∣ K.Q (v a)
    simpa only [pow_zero, mul_one] using hv.tail a htail
  obtain ⟨h0, h1⟩ := K.adapted_head_eq_canonical D 0 v hv hord
  rw [show (⟨0, K.rank_pos⟩ : Fin (m + 2)) = 0 from Fin.ext rfl] at h0
  let val := IsDiscreteValuationRing.addVal A
  have hval0 : val (G 0 0) = (ν : ℕ∞) := by
    apply addVal_eq_of_clipped_lt D _ _ hν
    simpa only [G, ← show ∀ x, K.Q x = K.h x x from fun _ => rfl, Nat.add_zero,
      min_eq_left hν.le, DVR.idealExponent_span_eq_addVal, ν] using h0
  have hval1 : val (G 1 1) = (ω : ℕ∞) := by
    apply addVal_eq_of_clipped_lt D _ _ hω
    simpa only [G, ← show ∀ x, K.Q x = K.h x x from fun _ => rfl, Nat.add_zero,
      min_eq_left hω.le, DVR.idealExponent_span_eq_addVal, ω] using h1 1 (by simp)
  have htop : K.pairingLattice π 0 = ⊤ := by
    ext x
    simp [pairingLattice]
  let b := Pi.basisFun A (Fin (m + 2))
  let w := v.map (LinearEquiv.ofTop (K.pairingLattice π 0) htop)
  let P := b.toMatrix w
  let _ := b.invertibleToMatrix w
  have hP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_invertible P)
  have hgram : LinearMap.BilinForm.toMatrix b K.h = K.gram := by
    simp only [b, LinearMap.BilinForm.toMatrix_basisFun, BasedLattice.h,
      LinearMap.BilinForm.toMatrix'_toBilin']
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b w K.h
  rw [hgram] at hchange
  have hliteral : LinearMap.BilinForm.toMatrix w K.h = G := by
    ext a j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hdet : IsUnit G.det := by
    rw [← hliteral, ← hchange, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hP.mul ((Matrix.isUnit_iff_isUnit_det _).mp
      (hM.factor_isUnit hπ₀ K.gram (by simp)))).mul hP
  rw [← signedDetDefect_pairingBasis_zero K D v]
  exact QuadraticDefect.two_head_principal_minor_defect_iff_nondegenerate
    (F := F) D hmOdd G hsymm hdet hdiag ν ω hval0 hval1 hνω hω ho basis _ hB

namespace JordanAssembly

variable {L : BasedLattice A F r} (J : L.JordanAssembly D.uniformizer) (j : J.index)
local notation "i" => J.scale j
local notation "M" => J.normalizedBlock hπ₀ j

/-- At an occupied even-rank index with two heads, the signed defect detects
whether the ambient norm-image radical is zero. -/
theorem occupied_twoHead_defect_iff_normImage_nondegenerate
    (hμ : L.normImageDefect D i = 2) (hn : Even (J.rank j)) :
    J.determinantDefect D i =
      ((L.canonicalNormExponent π hπ i + L.canonicalWeightExponent π hπ i - 2 * i : ℕ) : ℕ∞) ↔
    (L.normImagePairing D i).Nondegenerate := by
  obtain ⟨hnw, hw, ho⟩ := J.normalizedBlock_lowWeight_of_defect_two D j hμ
  obtain ⟨hnShift, hwShift⟩ := J.normalizedBlock_exponent_add_of_defect_two D j hμ
  have hthreshold : (M).canonicalNormExponent π hπ 0 + (M).canonicalWeightExponent π hπ 0 =
      L.canonicalNormExponent π hπ i + L.canonicalWeightExponent π hπ i - 2 * i := by
    omega
  have hM := J.normalizedBlock_modular hπ₀ j
  have h := normalized_twoHead_defect_iff_normImage_nondegenerate D (M) hM hn hnw hw ho
  rw [J.determinantDefect_scale D j, J.signedDetDefect_normalized D j hn, ← hthreshold, h]
  let := (M).normImage_finiteDimensional D 0
  let b := Module.finBasis κ ((M).NormImage D 0)
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.map (J.normalizedBlockNormImageEquiv D j hμ)),
    J.normImage_toMatrix_normalizedBlock D j hμ b]

end JordanAssembly
end LocalDensityMass.BasedLattice
