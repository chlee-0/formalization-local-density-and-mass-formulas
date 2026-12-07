import LocalDensityMass.Foundations.LatticeTheory.ModularPivot
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Basis.Prod

/-! The integral odd Jordan basis and its attained-scale grouping for the
bilinear lattice of Gan–Yu, Proposition 4.2 and Corollary 4.3. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}

/-- An integral basis of the lattice with unit-times-power Gram entries. -/
structure JordanBasis (L : BasedLattice A F n) (π : A) where
  basis : Module.Basis (Fin n) A (Fin n → A)
  scale : Fin n → ℕ
  unit : Fin n → Aˣ
  pairing : ∀ i j, L.h (basis i) (basis j) =
    if i = j then π ^ scale i * (unit i : A) else 0

omit [IsDomain A] in
private theorem exists_unit_norm [IsLocalRing A] (U : Matrix (Fin n) (Fin n) A)
    (hU : U.IsSymm) (htwo : IsUnit (2 : A))
    (hentry : ∃ j k, IsUnit (U j k)) :
    ∃ v : Fin n → A, IsUnit (U.toBilin' v v) := by
  obtain ⟨j, k, hjk⟩ := hentry
  let x : Fin n → A := Pi.single j 1
  let y : Fin n → A := Pi.single k 1
  have hxy : U.toBilin' (x + y) (x + y) =
      U.toBilin' x x + U.toBilin' y y + 2 * U j k := by
    have hs := (matrix_bilin_symmetric _ hU).eq x y
    have hxy := Matrix.toBilin'_single U j k
    change U.toBilin' x y = U j k at hxy
    simp only [map_add, LinearMap.add_apply]
    rw [← hs, hxy]
    ring
  have hsum : IsUnit (U.toBilin' (x + y) (x + y) +
      -(U.toBilin' x x + U.toBilin' y y)) := by
    rw [hxy]
    convert htwo.mul hjk using 1
    ring
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
  · exact ⟨x + y, hu⟩
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add ((IsUnit.neg_iff _).mp hu) with hx | hy
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩

/-- The odd polarization identity supplies a line at the minimum scale.
The integral complement yields the rank induction, with an empty terminal tail. -/
theorem exists_jordanBasis [IsDiscreteValuationRing A] (L : BasedLattice A F n)
    (π : A) (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    Nonempty (JordanBasis L π) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨s, U, hscale, hGram, hU, hentry⟩ := L.exists_primitiveScaleGram π hπ
    obtain ⟨v, ⟨u, hu⟩⟩ := exists_unit_norm U hU htwo hentry
    have hv : L.h v v = π ^ s * (u : A) := by
      rw [BasedLattice.h, hGram, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, ← hu]
    let e : (Fin 1 → A) →ₗ[A] (Fin n → A) := (LinearMap.proj 0).smulRight v
    let C : Matrix (Fin 1) (Fin 1) A := Matrix.diagonal (fun _ => (u : A))
    have hCd : IsUnit C.det := by
      simp [C, Matrix.det_fin_one]
    let M : BasedLattice A F 1 :=
      { rank_pos := Nat.one_pos
        gram := π ^ s • C
        gram_symmetric := by
          ext i j
          have hij : i = j := Subsingleton.elim _ _
          subst j
          rfl
        generic_det_ne_zero := by
          change ((algebraMap A F).mapMatrix (π ^ s • C)).det ≠ 0
          rw [← RingHom.map_det, Matrix.det_smul]
          exact fun hz => (mul_ne_zero (pow_ne_zero _ (pow_ne_zero s hπ.ne_zero))
            hCd.ne_zero) ((IsFractionRing.injective A F) (by simpa only [map_zero] using hz)) }
    let P := BasedLattice.ScaledUnimodularGram.ofDetFactorization (L := M) C hCd rfl
    have hline (x y : Fin 1 → A) : L.h (e x) (e y) = M.h x y := by
      change L.h (x 0 • v) (y 0 • v) = (π ^ s • C).toBilin' x y
      simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hv, Matrix.toBilin'_apply,
        C]
      ring
    have hdiv := L.blockScaleDivides_of_scaleIdeal e hscale.le
    let K := P.blockComplement e hπ.ne_zero hdiv
    let r := Module.finrank A K
    let bK := P.blockComplementBasis e hπ.ne_zero hdiv
    let E : ((Fin 1 → A) × (Fin r → A)) ≃ₗ[A] (Fin n → A) :=
      ((LinearEquiv.refl A (Fin 1 → A)).prodCongr bK.equivFun.symm).trans
        (P.blockSplitting e hπ.ne_zero hdiv hline)
    have hE (x y : (Fin 1 → A) × (Fin r → A)) :
        L.h (E x) (E y) = M.h x.1 y.1 +
          L.h (bK.equivFun.symm x.2 : Fin n → A) (bK.equivFun.symm y.2 : Fin n → A) :=
      P.blockSplitting_pairing e hπ.ne_zero hdiv hline
        (x.1, bK.equivFun.symm x.2) (y.1, bK.equivFun.symm y.2)
    have htail :
        ∃ (b : Module.Basis (Fin r) A (Fin r → A)) (t : Fin r → ℕ) (w : Fin r → Aˣ),
          ∀ i j, L.h (bK.equivFun.symm (b i) : Fin n → A)
            (bK.equivFun.symm (b j) : Fin n → A) =
              if i = j then π ^ t i * (w i : A) else 0 := by
      by_cases hr : 0 < r
      · obtain ⟨J⟩ := ih r (P.blockComplement_rank_lt e hπ.ne_zero hdiv hline)
          (P.complementLattice e hπ.ne_zero hdiv hline hr)
        refine ⟨J.basis, J.scale, J.unit, fun i j => ?_⟩
        rw [← P.complementLattice_pairing e hπ.ne_zero hdiv hline hr]
        exact J.pairing i j
      · have hz : r = 0 := Nat.eq_zero_of_not_pos hr
        refine ⟨Pi.basisFun A (Fin r), fun _ => 0, fun _ => 1, fun i _ => ?_⟩
        have hi := i.isLt
        omega
    obtain ⟨b, t, w, ht⟩ := htail
    let basis := ((Pi.basisFun A (Fin 1)).prod b).map E
    let scale : Fin 1 ⊕ Fin r → ℕ := Sum.elim (fun _ => s) t
    let unit : Fin 1 ⊕ Fin r → Aˣ := Sum.elim (fun _ => u) w
    have hp (i j : Fin 1 ⊕ Fin r) : L.h (basis i) (basis j) =
        if i = j then π ^ scale i * (unit i : A) else 0 := by
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have hij : i = j := Subsingleton.elim _ _
          subst j
          simp only [basis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
            Function.comp_apply, LinearMap.inl_apply]
          rw [hE]
          simp [BasedLattice.h, M, C, scale, unit]
        | inr j =>
          simp [basis, Module.Basis.prod_apply, hE]
      | inr i =>
        cases j with
        | inl j =>
          simp [basis, Module.Basis.prod_apply, hE]
        | inr j =>
          simpa [basis, Module.Basis.prod_apply, hE, scale, unit] using ht i j
    let f : (Fin 1 ⊕ Fin r) ≃ Fin n := finSumFinEquiv.trans
      (finCongr (P.blockComplement_rank e hπ.ne_zero hdiv hline))
    refine ⟨⟨basis.reindex f, scale ∘ f.symm, unit ∘ f.symm, fun i j => ?_⟩⟩
    simpa only [Module.Basis.reindex_apply, Function.comp_apply, f.symm.apply_eq_iff_eq]
      using hp (f.symm i) (f.symm j)

namespace JordanBasis

variable {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The diagonal Gram matrix in the integral basis. -/
theorem gram_in_basis :
    LinearMap.BilinForm.toMatrix J.basis L.h =
      Matrix.diagonal (fun i => π ^ J.scale i * (J.unit i : A)) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, J.pairing, Matrix.diagonal_apply]

/-- Exactly the scales attained by the constructed basis. -/
def occurringScales : Finset ℕ := Finset.univ.image J.scale

abbrev ScaleIndex := ↥J.occurringScales

abbrev ScaleFiber (s : J.ScaleIndex) := {i : Fin n // J.scale i = s.val}

/-- The normalized Gram of a block on its basis indices. -/
def normalizedGram (s : J.ScaleIndex) : Matrix (J.ScaleFiber s) (J.ScaleFiber s) A :=
  Matrix.diagonal (fun i => (J.unit i.val : A))

/-- The normalized Gram is unimodular over the integral ring. -/
theorem normalizedGram_isUnit (s : J.ScaleIndex) : IsUnit (J.normalizedGram s) := by
  exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => (J.unit i.val).isUnit)

private def scaleEquiv : (Σ s : J.ScaleIndex, J.ScaleFiber s) ≃ Fin n :=
  Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Integral isomorphism from the attained-scale block coordinates to the
lattice, through the same Jordan basis. -/
def groupedCoordinates : ((s : J.ScaleIndex) → J.ScaleFiber s → A) ≃ₗ[A] (Fin n → A) :=
  (LinearEquiv.piCurry A (fun (s : J.ScaleIndex) (_ : J.ScaleFiber s) => A)).symm.trans
    ((LinearEquiv.piCongrLeft' A
      (fun _ : Σ s : J.ScaleIndex, J.ScaleFiber s => A) J.scaleEquiv).trans J.basis.equivFun.symm)

/-- The pairing is the orthogonal sum of the scaled normalized forms. -/
theorem grouped_pairing (x y : (s : J.ScaleIndex) → J.ScaleFiber s → A) :
    L.h (J.groupedCoordinates x) (J.groupedCoordinates y) =
      ∑ s : J.ScaleIndex, π ^ s.val * (J.normalizedGram s).toBilin' (x s) (y s) := by
  let X := fun i => x (J.scaleEquiv.symm i).1 (J.scaleEquiv.symm i).2
  let Y := fun i => y (J.scaleEquiv.symm i).1 (J.scaleEquiv.symm i).2
  change L.h (J.basis.equivFun.symm X) (J.basis.equivFun.symm Y) = _
  rw [← LinearMap.BilinForm.dotProduct_toMatrix_mulVec J.basis, J.gram_in_basis]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have h (s : J.ScaleIndex) :
      π ^ s.val * (J.normalizedGram s).toBilin' (x s) (y s) =
        ∑ i : J.ScaleFiber s, x s i * (π ^ s.val * (J.unit i.val : A) * y s i) := by
    rw [normalizedGram, Matrix.toBilin'_apply', dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal]
    ring
  simp only [h]
  calc
    _ = ∑ p : (Σ s : J.ScaleIndex, J.ScaleFiber s),
        x p.1 p.2 * (π ^ p.1.val * (J.unit p.2.val : A) * y p.1 p.2) := by
      apply Fintype.sum_equiv J.scaleEquiv.symm
      intro i
      have hi : (J.scaleEquiv.symm i).2.val = i := by
        change J.scaleEquiv (J.scaleEquiv.symm i) = i
        exact J.scaleEquiv.apply_symm_apply i
      have hscale : J.scale i = (J.scaleEquiv.symm i).1.val := by
        simpa only [hi] using (J.scaleEquiv.symm i).2.property
      change X i * (π ^ J.scale i * (J.unit i : A) * Y i) =
        X i * (π ^ (J.scaleEquiv.symm i).1.val * (J.unit (J.scaleEquiv.symm i).2.val : A) * Y i)
      rw [hscale, hi]
    _ = _ := by rw [Fintype.sum_sigma]

end JordanBasis
end LocalDensity.Odd
