import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOneHeadTail
import LocalDensityMass.Lattice.OddQuotientResidueRadicalBasis
import LocalDensityMass.Lattice.OddQuotientTailBasisLift
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOneHeadReadout

/-! Identify the lifted generator of the one-head polar radical. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

open scoped BigOperators Matrix

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {m : ℕ}
variable (L : BasedLattice A F (m + 2)) (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local notation "val" => IsDiscreteValuationRing.addVal A
local instance oneHeadGeneratorPairingModule : Module κ (L.PairingNondegenerateQuotient π 0) :=
  L.pairingNondegenerateModule π 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- The integral orthogonal line lifts a generator of the polar radical.
Its quadratic value is the reduction of its half-Gram entry, with the threshold
computed on the trailing principal minor. -/
theorem odd_quotientone_head_lifted_radical_generator
    (hM : L.IsModular π 0) (hn : Odd (m + 1))
    (v : Module.Basis (Fin (m + 2)) A ↥(L.pairingLattice π 0))
    (hv : L.IsNormAdaptedBasis D 0 v)
    (hord : ∀ a b : Fin (m + 2), a.val = 0 → b.val = 1 →
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v a : Fin (m + 2) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat ≤
      (min (DVR.idealExponent π hπ (Ideal.span {L.Q (v b : Fin (m + 2) → A)}))
        ((e + 0 : ℕ) : ℕ∞)).toNat)
    (hν : L.canonicalNormExponent π hπ 0 < e)
    (hω : L.canonicalWeightExponent π hπ 0 = e)
    (ho : (e - L.canonicalNormExponent π hπ 0) % 2 = 1) :
    let C := (Matrix.submatrix (fun a b : Fin (m + 2) => L.h (v a) (v b))
      Fin.succ Fin.succ)
    let Q := L.normImageQuadratic D 0 (L.unimodular_noVertex D hM hω ho)
    Module.finrank κ (Quadratic.polarRadical Q) = 1 ∧
    ∃ (x : L.normLattice π 0) (a : A),
      x.val ∈ Submodule.span A (Set.range
        (fun j : Fin (m + 1) => (v j.succ : Fin (m + 2) → A))) ∧
      let z := L.normImageEquiv D 0 (Submodule.Quotient.mk x)
      z ∈ Quadratic.polarRadical Q ∧ z ≠ 0 ∧
      L.Q x = 2 * a ∧ val (L.Q x) = val C.det ∧
      Q z = D.reduction a ∧ (Q z ≠ 0 ↔ val C.det = (e : ℕ∞)) := by
  classical
  let hi := L.unimodular_noVertex D hM hω ho
  let Q := L.normImageQuadratic D 0 hi
  let ι := Fin m ⊕ Fin 1
  let equiv : ι ≃ Fin (m + 1) := finSumFinEquiv
  let C₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
    Matrix.submatrix (fun a b : Fin (m + 2) => L.h (v a) (v b)) Fin.succ Fin.succ
  let C : Matrix ι ι A := C₀.submatrix equiv equiv
  obtain ⟨htail, b₀, hb₀, hC₀⟩ :=
    L.normImage_exists_basis_oneHead_tail_toMatrix D hM v hv hord hν hω
  let b := b₀.reindex equiv.symm
  have hC : LinearMap.BilinForm.toMatrix b (L.normImagePairing D 0) = C.map D.reduction := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change L.normImagePairing D 0 (b i) (b j) = D.reduction (C₀ (equiv i) (equiv j))
    have hij := congrFun (congrFun hC₀ (equiv i)) (equiv j)
    rw [LinearMap.BilinForm.toMatrix_apply] at hij
    simpa only [b, Module.Basis.reindex_apply, Equiv.symm_symm, Matrix.map_apply, C₀] using hij
  have hCsymm : C.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact L.h_symmetric.eq _ _
  let w : ι → L.normLattice π 0 := fun j =>
    ⟨(v (equiv j).succ).val, htail (equiv j)⟩
  have hdiag (j : ι) : (2 : A) ∣ C j j := by
    have hj := (w j).property.2
    change (2 * π ^ 0 : A) ∣ C j j at hj
    simpa only [pow_zero, mul_one] using hj
  obtain ⟨hR, d, hrad, hd, hP, hU, hb⟩ :=
    L.odd_quotientone_head_exists_residue_radical_basis D hM hn hν hω ho b
  let P := b.toMatrix d
  change (Pᵀ * (L.normImagePairing D 0).toMatrix b * P).toBlocks₁₁.det ≠ 0 at hU
  change (Pᵀ * (L.normImagePairing D 0).toMatrix b * P).toBlocks₁₂ = 0 at hb
  rw [hC] at hU hb
  obtain ⟨T, U, c, hT, _, _, _, hc, hsplit, hval⟩ :=
    PrincipalMinor.oneHead_tail_lift_and_split D C hCsymm hdiag P hP hU hb
  let last : ι := Sum.inr 0
  let x : L.normLattice π 0 := ∑ j, T j last • w j
  let z := L.normImageEquiv D 0 (Submodule.Quotient.mk x)
  let X := L.pairingRadicalIn D 0
  let f : L.normLattice π 0 →ₗ[A] L.PairingNondegenerateQuotient π 0 :=
    X.mkQ.comp (Submodule.inclusion (L.normLattice_le_pairingLattice π 0))
  have hf (a : A) (y : L.normLattice π 0) : f (a • y) = D.reduction a • f y := by
    rw [map_smul]
    exact (ResidueScalars.module_map_smul D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel X
        (fun y => L.pairingPiMultiple_le_X π 0 ⟨y, rfl⟩)) a _).symm
  have hw (j : ι) : f (w j) = (b j : L.PairingNondegenerateQuotient π 0) := by
    change X.mkQ (v (equiv j).succ) = (b j : L.PairingNondegenerateQuotient π 0)
    change (L.pairingRadicalIn D 0).mkQ (v (equiv j).succ) =
      (b j : L.PairingNondegenerateQuotient π 0)
    simpa only [b, Module.Basis.reindex_apply, Equiv.symm_symm] using (hb₀ (equiv j)).symm
  have hz : z = d last := by
    apply Subtype.ext
    change f x = (d last : L.PairingNondegenerateQuotient π 0)
    have hcoeff (j : ι) : D.reduction (T j last) = b.repr (d last) j := by
      have hj := congrFun (congrFun hT j) last
      simpa only [Matrix.map_apply, P, Module.Basis.toMatrix_apply] using hj
    simp only [x, map_sum, hf, hw, hcoeff]
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (L.normImage D 0).subtype (b.sum_repr (d last))
  have hxsum : x.val = ∑ j, T j last • (v (equiv j).succ).val := by
    change (L.normLattice π 0).subtype x = _
    simp only [x, map_sum, map_smul] <;> rfl
  have hxspan : x.val ∈ Submodule.span A (Set.range
      (fun j : Fin (m + 1) => (v j.succ : Fin (m + 2) → A))) := by
    rw [hxsum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨equiv j, rfl⟩)
  have hxQ : L.Q x = c := by
    have hentry := congrFun (congrFun hsplit last) last
    change (Tᵀ * C * T) last last = c at hentry
    rw [Matrix.mul_assoc, Matrix.mul_apply] at hentry
    simp only [Matrix.transpose_apply, Matrix.mul_apply] at hentry
    change L.h x.val x.val = c
    rw [hxsum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← hentry]
    refine Finset.sum_congr rfl ?_
    intro i _
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    change T j last * L.h (v (equiv j).succ) (v (equiv i).succ) =
      L.h (v (equiv i).succ) (v (equiv j).succ) * T j last
    rw [L.h_symmetric.eq, mul_comm]
  have hdet : C.det = C₀.det := by
    exact Matrix.det_submatrix_equiv_self equiv C₀
  have hxval : val (L.Q x) = val C₀.det := by rw [hxQ, ← hdet, hval]
  obtain ⟨a, ha⟩ := hc
  refine ⟨hR, x, a, hxspan, ?_, ?_, hxQ.trans ha, hxval, ?_, ?_⟩
  · change z ∈ Quadratic.polarRadical Q
    rw [hz]
    exact hrad
  · change z ≠ 0
    rw [hz]
    exact hd
  · exact L.odd_quotientone_head_quadratic_readout D hi x a (hxQ.trans ha)
  · exact L.odd_quotientone_head_quadratic_ne_zero_iff D hi x C₀.det hxval.symm

end LocalDensityMass.BasedLattice
