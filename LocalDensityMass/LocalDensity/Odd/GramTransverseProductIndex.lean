import LocalDensityMass.LocalDensity.Odd.GramTransverseProductTranslation
import LocalDensityMass.LocalDensity.Basic.DVRDeterminantIndex

/-! The index of the integral image of the odd Gram-tube chart derivative. -/

noncomputable section

open Filter Topology
open scoped BigOperators Matrix.Norms.Elementwise

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private theorem addVal_toNat_of_norm_eq_pow (A : Subring K) [IsDiscreteValuationRing A]
    (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) (π : A) (hπ : Irreducible π)
    (hπnorm : ‖(π : K)‖ < 1) (x : A) (hx : x ≠ 0) (k : ℕ)
    (hnorm : ‖(x : K)‖ = ‖(π : K)‖ ^ k) :
    (IsDiscreteValuationRing.addVal A x).toNat = k := by
  obtain ⟨m, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  have hunit := (hball ((u : A) : K)).mp (u : A).property
  have hinv := (hball ((↑u⁻¹ : A) : K)).mp (↑u⁻¹ : A).property
  have hprod : ‖((u : A) : K)‖ * ‖((↑u⁻¹ : A) : K)‖ = 1 := by
    rw [← norm_mul]
    change ‖(((u : A) * (↑u⁻¹ : A) : A) : K)‖ = 1
    rw [Units.mul_inv, Subring.coe_one, norm_one]
  have hu : ‖((u : A) : K)‖ = 1 := by
    refine le_antisymm hunit ?_
    rw [← hprod]
    exact mul_le_of_le_one_right (norm_nonneg _) hinv
  have heq : ‖(π : K)‖ ^ m = ‖(π : K)‖ ^ k := by
    rw [h, Subring.coe_mul, Subring.coe_pow, norm_mul, hu, one_mul] at hnorm
    simpa only [norm_pow] using hnorm
  have hπK : (π : K) ≠ 0 := fun hz => hπ.ne_zero (Subtype.ext hz)
  have hmk : m = k := (pow_right_strictAnti₀ (norm_pos_iff.mpr hπK) hπnorm).injective heq
  rw [h, IsDiscreteValuationRing.addVal_def' u hπ, ENat.toNat_natCast, hmk]

private def integralCoordinatesInclusion (n : ℕ) (A : Subring K) :
    ((Lower n → A) × (Upper n → A)) →+ ((Lower n → K) × (Upper n → K)) where
  toFun x := (fun q => (x.1 q : K), fun q => (x.2 q : K))
  map_zero' := rfl
  map_add' _ _ := rfl

private def targetInclusion (n : ℕ) (A : Subring K) :
    Matrix (Fin n) (Fin n) A →+ Matrix (Fin n) (Fin n) K where
  toFun x a b := (x a b : K)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficient-valued lower and normalized upper coordinates in the chart. -/
def gramTubeSourceLattice (n : ℕ) (A : Subring K) :
    AddSubgroup ((Lower n → K) × (Upper n → K)) :=
  (⊤ : AddSubgroup ((Lower n → A) × (Upper n → A))).map (integralCoordinatesInclusion n A)

/-- Coefficient-valued matrices in the ambient coordinates. -/
def gramTubeTargetLattice (n : ℕ) (A : Subring K) : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
  (⊤ : AddSubgroup (Matrix (Fin n) (Fin n) A)).map (targetInclusion n A)

/-- The field derivative sends the chart lattice into the ambient matrix lattice.
Its relative index is the residue cardinality raised to the exponent in its
computed determinant modulus. -/
theorem gramTubeIntegralDerivative_image_index [CompleteSpace K]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) (π : A) (hπ : Irreducible π)
    (hπnorm : ‖(π : K)‖ < 1) (D : L × V →L[K] M)
    (hD : ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) → ∀ a b, D v a b ∈ A)
    (hdet : (gramTubeMatrixOfDerivative D).det ≠ 0) (k : ℕ)
    (hnorm : ‖(gramTubeMatrixOfDerivative D).det‖ = ‖(π : K)‖ ^ k) :
    let e := gramTubeDerivativeContinuousEquiv D hdet
    let P := gramTubeSourceLattice n A
    let Q := gramTubeTargetLattice n A
    let U := P.map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom
    U ≤ Q ∧ U.relIndex Q = LocalDensityMass.Hanke.DVR.q A ^ k := by
  classical
  dsimp only
  let e := gramTubeDerivativeContinuousEquiv D hdet
  let a := integralCoordinatesInclusion n A
  let b := targetInclusion n A
  let f := gramTubeIntegralDerivative A D hD
  have ha : Function.Injective a := by
    intro x y h
    apply Prod.ext
    · funext p
      exact Subtype.ext (congrFun (congrArg Prod.fst h) p)
    · funext p
      exact Subtype.ext (congrFun (congrArg Prod.snd h) p)
  have hb : Function.Injective b := by
    intro x y h
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  have hcomm : b.comp f.toAddMonoidHom = e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom.comp a := by
    apply AddMonoidHom.ext
    intro x
    change D (a x) = e (a x)
    exact (DFunLike.congr_fun (gramTubeDerivativeContinuousEquiv_toContinuousLinearMap D hdet)
      (a x)).symm
  have hf : Function.Injective f := by
    intro x y hxy
    apply ha
    apply e.injective
    calc
      e (a x) = b (f x) := (DFunLike.congr_fun hcomm x).symm
      _ = b (f y) := congrArg b hxy
      _ = e (a y) := DFunLike.congr_fun hcomm y
  have hrange : (⊤ : AddSubgroup ((Lower n → A) × (Upper n → A))).map f.toAddMonoidHom =
      (LinearMap.range f).toAddSubgroup := by
    ext y
    constructor
    · rintro ⟨x, _, h⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨x, trivial, h⟩
  have himage : (gramTubeSourceLattice n A).map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom =
      (LinearMap.range f).toAddSubgroup.map b := by
    change ((⊤ : AddSubgroup ((Lower n → A) × (Upper n → A))).map a).map
        e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom = _
    rw [AddSubgroup.map_map, ← hcomm, ← AddSubgroup.map_map, hrange]
  let δ : A := (LinearMap.toMatrix (gramTubeSourceBasis A n) (gramTubeTargetBasis A n) f).det
  have hδ : (δ : K) = (gramTubeMatrixOfDerivative D).det :=
    gramTubeIntegralDerivative_det A D hD
  have hδne : δ ≠ 0 := by
    intro hz
    apply hdet
    rw [← hδ, hz, Subring.coe_zero]
  have hval : (IsDiscreteValuationRing.addVal A δ).toNat = k :=
    addVal_toNat_of_norm_eq_pow A hball π hπ hπnorm δ hδne k (by rw [hδ]; exact hnorm)
  change (gramTubeSourceLattice n A).map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom ≤
      (⊤ : AddSubgroup (Matrix (Fin n) (Fin n) A)).map b ∧
    ((gramTubeSourceLattice n A).map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom).relIndex
      ((⊤ : AddSubgroup (Matrix (Fin n) (Fin n) A)).map b) = _
  rw [himage]
  refine ⟨AddSubgroup.map_mono le_top, ?_⟩
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hb, AddSubgroup.relIndex_top_right]
  change Nat.card (Matrix (Fin n) (Fin n) A ⧸ LinearMap.range f) = _
  rw [LocalDensity.card_quotient_range_eq_q_pow_det
    (gramTubeSourceBasis A n) (gramTubeTargetBasis A n) f hf]
  change LocalDensityMass.Hanke.DVR.q A ^ (IsDiscreteValuationRing.addVal A δ).toNat = _
  rw [hval]

/-- The chart at the integral isometry and transverse displacement has
the stated finite image index for its strict derivative. -/
theorem integralGramTube_productAtIsometry_with_index [CompleteSpace K]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ (φ : L → M) (ψ : V → V) (D : L × V →L[K] M)
      (hdet : (gramTubeMatrixOfDerivative D).det ≠ 0),
      φ 0 = g ∧ ψ (incl (E z)) = incl z ∧
      (∀ᶠ x in nhds (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      (∀ᶠ y in nhds (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
      HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
        D (0, incl (E z)) ∧
      let e := gramTubeDerivativeContinuousEquiv D hdet
      let Q := gramTubeTargetLattice n A
      let U := (gramTubeSourceLattice n A).map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom
      U ≤ Q ∧ U.relIndex Q = LocalDensityMass.Hanke.DVR.q A ^ (∑ p : Upper n, (j - s p.val.1)) ∧
        U.IsFiniteRelIndex Q := by
  dsimp only
  have hπK : (π : K) ≠ 0 := fun hz => hπirred.ne_zero (Subtype.ext hz)
  obtain ⟨φ, ψ, D, hφ, hψ, hgroup, hinverse, hderiv, hnorm, hD⟩ :=
    integralGramTube_productAtIsometry_with_lattice
      A hA I π hπK hπ hna hπnorm hTwo hTwoNorm s u hu j hs z
      (fun p => (hball (z p : K)).mp (z p).property) g hgA hg
  have hdet : (gramTubeMatrixOfDerivative D).det ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm.symm ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr hπK))
  obtain ⟨hle, hindex⟩ := gramTubeIntegralDerivative_image_index
    A hball π hπirred hπnorm D (hD hsorted hball) hdet _ hnorm
  refine ⟨φ, ψ, D, hdet, hφ, hψ, hgroup, hinverse, hderiv, hle, hindex, ?_⟩
  apply AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
  rw [hindex]
  exact pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne'

end LocalDensity.Odd.GramTransverseCoordinates
