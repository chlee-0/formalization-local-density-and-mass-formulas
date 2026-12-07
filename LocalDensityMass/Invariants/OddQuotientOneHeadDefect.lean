import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOneHeadGenerator
import LocalDensityMass.Invariants.OddQuotientAdaptedDeterminant
import LocalDensityMass.Manuscript.Section07.OneHeadPrincipalMinor

/-! The determinant threshold on the radical in the normalized one-head case. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

open scoped Matrix

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {m : ℕ}
variable (L : BasedLattice A F (m + 2)) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local notation "ν" => L.canonicalNormExponent π hπ 0
local notation "val" => IsDiscreteValuationRing.addVal A
local instance oneHeadDefectPairingModule : Module κ (L.PairingNondegenerateQuotient π 0) :=
  L.pairingNondegenerateModule π 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- In the one-head branch the quadratic form is nonzero on the polar radical exactly at the signed determinant defect. -/
theorem odd_quotientone_head_radical_nonzero_iff_signed_defect
    (hM : L.IsModular π 0) (hn : Odd (m + 1)) (hν : ν < e)
    (hω : L.canonicalWeightExponent π hπ 0 = e)
    (ho : (e - ν) % 2 = 1) :
    let Q := L.normImageQuadratic D 0 (L.unimodular_noVertex D hM hω ho)
    let R := Quadratic.polarRadical Q
    Module.finrank κ R = 1 ∧
    ((∃ z ∈ R, Q z ≠ 0) ↔
      QuadraticDefect.exponent (A := A) π hπ
        ((-1 : F) ^ ((m + 2) / 2) * (L.gram.map (algebraMap A F)).det) = ((e + ν : ℕ) : ℕ∞)) := by
  classical
  let hi := L.unimodular_noVertex D hM hω ho
  let Q := L.normImageQuadratic D 0 hi
  let R := Quadratic.polarRadical Q
  haveI := L.pairingNondegenerate_finiteDimensional 0 D
  obtain ⟨v, hv, hord⟩ := L.exists_normAdaptedBasis D 0
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) A := fun a b => L.h (v a) (v b)
  obtain ⟨htail, _, _, _⟩ := L.normImage_exists_basis_oneHead_tail_toMatrix D hM v hv hord hν hω
  have hdiag (j : Fin (m + 2)) (hj : j ≠ 0) : (2 : A) ∣ M j j := by
    induction j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ i =>
      have h := (htail i).2
      change (2 * π ^ 0 : A) ∣ M i.succ i.succ at h
      simpa only [pow_zero, mul_one] using h
  have hsymm : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact L.h_symmetric.eq _ _
  obtain ⟨hhead, _⟩ := L.adapted_head_eq_canonical D 0 v hv hord
  have hclipped : (min (val (M 0 0)) (e : ℕ∞)).toNat = ν := by
    rw [show (⟨0, L.rank_pos⟩ : Fin (m + 2)) = 0 from Fin.ext rfl] at hhead
    simpa only [M, ← show ∀ x, L.Q x = L.h x x from fun _ => rfl, Nat.add_zero,
      min_eq_left hν.le, DVR.idealExponent_span_eq_addVal] using hhead
  have hheadVal : val (M 0 0) = (ν : ℕ∞) := by
    have hfinite := ne_top_of_le_ne_top (ENat.natCast_ne_top e)
      (min_le_right (val (M 0 0)) (e : ℕ∞))
    have hcast := ENat.natCast_toNat hfinite
    rw [hclipped] at hcast
    rcases le_total (val (M 0 0)) (e : ℕ∞) with hle | hge
    · rw [min_eq_left hle] at hcast
      exact hcast.symm
    · rw [min_eq_right hge] at hcast
      exact (Nat.ne_of_lt hν (ENat.natCast_inj.mp hcast)).elim
  have htop : L.pairingLattice π 0 = ⊤ := by
    ext x
    simp [pairingLattice]
  let b := Pi.basisFun A (Fin (m + 2))
  let w := v.map (LinearEquiv.ofTop (L.pairingLattice π 0) htop)
  let P := b.toMatrix w
  letI := b.invertibleToMatrix w
  have hP : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_invertible P)
  have hgram : LinearMap.BilinForm.toMatrix b L.h = L.gram := by
    simp only [b, LinearMap.BilinForm.toMatrix_basisFun, BasedLattice.h,
      LinearMap.BilinForm.toMatrix'_toBilin']
  have hliteral : LinearMap.BilinForm.toMatrix w L.h = M := by
    ext a c
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hdet : IsUnit M.det := by
    have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b w L.h
    rw [hgram, hliteral] at hchange
    rw [← hchange, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hg := hM.factor_isUnit D.uniformizer_irreducible.ne_zero L.gram (by simp)
    exact (hP.mul ((Matrix.isUnit_iff_isUnit_det L.gram).mp hg)).mul hP
  have hcriterion := QuadraticDefect.one_head_principal_minor_defect_iff
    (F := F) D hn M hsymm hdet hdiag ν hheadVal hν ho
  have hsame := signedDetDefect_pairingBasis_zero L D v
  change QuadraticDefect.exponent (A := A) π hπ
    (algebraMap A F ((-1 : A) ^ ((m + 2) / 2) * M.det)) = _ at hsame
  rw [hsame] at hcriterion
  obtain ⟨hR, x, _, _, hzR, hz0, _, _, _, hthreshold⟩ :=
    L.odd_quotientone_head_lifted_radical_generator D hM hn v hv hord hν hω ho
  let z := L.normImageEquiv D 0 (Submodule.Quotient.mk x)
  have hline : Submodule.span κ {z} = R := by
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hzR)
    rw [finrank_span_singleton hz0]
    exact hR.symm
  have htest : (∃ y ∈ R, Q y ≠ 0) ↔ Q z ≠ 0 := by
    constructor
    · rintro ⟨y, hy, hqy⟩ hqz
      rw [← hline] at hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact hqy (by rw [QuadraticMap.map_smul, hqz, smul_zero])
    · exact fun hz => ⟨z, hzR, hz⟩
  exact ⟨hR, htest.trans (hthreshold.trans hcriterion.symm)⟩

end LocalDensityMass.BasedLattice
