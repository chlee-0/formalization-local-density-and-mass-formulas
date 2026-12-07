import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramDensityStabilization
import Mathlib.RingTheory.Nilpotent.Basic

/-! Deep symmetric target shifts on the same Gram map used by the local counts. -/

namespace LocalDensityMass.MassFormula

open Matrix
open scoped Matrix

section Fibres

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Right multiplication by the supplied congruence identifies the two all-matrix Gram fibres. -/
def gramFibreEquiv (H T : Matrix (Fin n) (Fin n) R)
    (U : (Matrix (Fin n) (Fin n) R)ˣ) (hU : U.valᵀ * H * U.val = T) :
    {X : Matrix (Fin n) (Fin n) R // Xᵀ * H * X = H} ≃
      {Y : Matrix (Fin n) (Fin n) R // Yᵀ * H * Y = T} where
  toFun X := ⟨X.val * U.val, by
    calc
      (X.val * U.val)ᵀ * H * (X.val * U.val) = U.valᵀ *
          (X.valᵀ * H * X.val) * U.val := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = T := by rw [X.property, hU]⟩
  invFun Y := ⟨Y.val * (U⁻¹).val, by
    have hInv : (U⁻¹).valᵀ * T * (U⁻¹).val = H := by
      rw [← hU]
      calc
        _ = (U.val * (U⁻¹).val)ᵀ * H * (U.val * (U⁻¹).val) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = H := by simp
    calc
      (Y.val * (U⁻¹).val)ᵀ * H * (Y.val * (U⁻¹).val) =
          (U⁻¹).valᵀ * (Y.valᵀ * H * Y.val) * (U⁻¹).val := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H := by rw [Y.property, hInv]⟩
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv Y := Subtype.ext (by simp [Matrix.mul_assoc])

end Fibres

section DeepTarget

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {n : ℕ}

/-- The integral adjugate derivative gives every target shift at depth
`m+s` once the quadratic remainder vanishes at the receiving precision.
The unit works on the whole fibre over the same target. -/
theorem exists_gramTargetUnit (L : BasedLattice A F n) (π : A) (k m s : ℕ)
    (hkm : k ≤ 2 * m) (u : Aˣ) (hu : 2 * L.gram.det = (u : A) * π ^ s)
    (S : Matrix (Fin n) (Fin n) A) (hS : S.IsSymm) :
    let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
    let G := q.mapMatrix L.gram
    ∃ U : (Matrix (Fin n) (Fin n) (CongruenceRing π k))ˣ,
      U.valᵀ * G * U.val =
        G + q (π ^ (m + s)) • q.mapMatrix S := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
  let c := π ^ m
  let W := L.gram.adjugate * (((u⁻¹ : Aˣ) : A) • S)
  have h1 : L.gramValue 1 = L.gram := by
    simp [BasedLattice.gramValue]
  have hderiv : L.gramDerivative 1 W = π ^ s • S := by
    have hd := L.gramDerivative_adjugate 1 (((u⁻¹ : Aˣ) : A) • S) (hS.smul _)
    rw [h1, Matrix.one_mul, hu, smul_smul] at hd
    change L.gramDerivative 1 W = _ at hd
    have he : ((u : A) * π ^ s) * ((u⁻¹ : Aˣ) : A) = π ^ s := by
      rw [mul_right_comm, Units.mul_inv, one_mul]
    rwa [he] at hd
  have hc : q (c ^ 2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    change π ^ k ∣ (π ^ m) ^ 2
    rw [← pow_mul]
    exact pow_dvd_pow π (by omega)
  have hc' : (q c) ^ 2 = 0 := by simpa only [map_pow] using hc
  have hnil : IsNilpotent (q c • q.mapMatrix W) := by
    refine ⟨2, ?_⟩
    rw [smul_pow, hc', zero_smul]
  obtain ⟨U, hU⟩ := hnil.isUnit_one_add
  refine ⟨U, ?_⟩
  have hexact := congrArg q.mapMatrix (L.gramValue_taylor 1 W c)
  rw [h1, hderiv, smul_smul, ← pow_add] at hexact
  have hmap_smul (a : A) (M : Matrix (Fin n) (Fin n) A) :
      q.mapMatrix (a • M) = q a • q.mapMatrix M := by
    ext i j
    exact map_mul q _ _
  have hmap_transpose (M : Matrix (Fin n) (Fin n) A) :
      q.mapMatrix Mᵀ = (q.mapMatrix M)ᵀ := rfl
  simp only [BasedLattice.gramValue, map_mul, map_add, map_one,
    hmap_transpose, hmap_smul, hc, zero_smul, add_zero] at hexact
  rw [hU]
  exact hexact

end DeepTarget

end LocalDensityMass.MassFormula
