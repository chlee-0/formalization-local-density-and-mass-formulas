import LocalDensityMass.Invariants.CanonicalParity
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Identify the signed determinant of the literal adapted Gram in Proposition 7.3. -/

noncomputable section

namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- At scale zero every integral basis of the pairing lattice gives the same
normalized defect of the signed `h`-Gram. -/
theorem signedDetDefect_pairingBasis_zero (L : BasedLattice A F n) (D : DyadicBase A κ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer 0)) :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F ((-1 : A) ^ (n / 2) *
        Matrix.det (fun a b : Fin n => L.h (v a) (v b)))) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F) ^ (n / 2) * (L.gram.map (algebraMap A F)).det) := by
  have htop : L.pairingLattice D.uniformizer 0 = ⊤ := by
    ext x
    simp [pairingLattice]
  let b := Pi.basisFun A (Fin n)
  let w := v.map (LinearEquiv.ofTop (L.pairingLattice D.uniformizer 0) htop)
  let P := b.toMatrix w
  let _ := b.invertibleToMatrix w
  have hdet : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_invertible P)
  have hgram : LinearMap.BilinForm.toMatrix b L.h = L.gram := by
    simp only [b, LinearMap.BilinForm.toMatrix_basisFun, BasedLattice.h,
      LinearMap.BilinForm.toMatrix'_toBilin']
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b w L.h
  rw [hgram] at hchange
  have hliteral : LinearMap.BilinForm.toMatrix w L.h =
      (fun a b : Fin n => L.h (v a) (v b) : Matrix (Fin n) (Fin n) A) := by
    ext a c
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hdet_change :
      Matrix.det (fun a b : Fin n => L.h (v a) (v b)) =
        L.gram.det * P.det ^ 2 := by
    rw [← hliteral, ← hchange, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    change P.det * L.gram.det * P.det = _
    ring
  have hP : algebraMap A F P.det ≠ 0 := (hdet.map (algebraMap A F)).ne_zero
  rw [hdet_change, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, ← mul_assoc,
    RingHom.map_det, RingHom.mapMatrix_apply, QuadraticDefect.exponent_square_mul _ _ _ _ hP]

namespace JordanAssembly

/-- The determinant of the author's adapted `h`-Gram of the normalized block
has the occupied-scale defect `δᵢ*`. -/
theorem determinantDefect_eq_normalizedBlock_pairingBasis
    {L : BasedLattice A F n} (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer) (j : J.index) (hn : Even (J.rank j))
    (v : Module.Basis (Fin (J.rank j)) A
      ↥((J.normalizedBlock D.uniformizer_irreducible.ne_zero j).pairingLattice D.uniformizer 0)) :
    J.determinantDefect D (J.scale j) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F ((-1 : A) ^ (J.rank j / 2) *
        Matrix.det (fun a b : Fin (J.rank j) =>
          (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).h (v a) (v b)))) := by
  rw [J.determinantDefect_scale D j, J.signedDetDefect_normalized D j hn]
  exact (signedDetDefect_pairingBasis_zero _ D v).symm

end JordanAssembly

end LocalDensityMass.BasedLattice
