import LocalDensityMass.Foundations.Smoothness.EtaleWholePoint

/-! Specialize the finite-etale dictionary to exact integral Gram matrices. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem choIntegralGram_det_isUnit (g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose * L.gram * g = L.gram) : IsUnit g.det := by
  have hd := congrArg Matrix.det hg
  simp only [Matrix.det_mul, Matrix.det_transpose] at hd
  have hh : L.gram.det * g.det ^ 2 = L.gram.det * 1 := by
    calc
      _ = g.det * L.gram.det * g.det := by ring
      _ = L.gram.det := hd
      _ = _ := (mul_one _).symm
  have he : g.det ^ 2 = 1 := mul_left_cancel₀ L.initialEnd_gramBound.1 hh
  have hu : IsUnit (g.det ^ 2) := by rw [he]; exact isUnit_one
  exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hu

/-- No caller invertibility: it follows from the exact Gram equation over A. -/
def integralCapturePoint (g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose * L.gram * g = L.gram) : NaiveOrthogonal.Point L.gram A where
  matrix := g
  inverse := g⁻¹
  mul_inverse := Matrix.mul_nonsing_inv _ (choIntegralGram_det_isUnit L g hg)
  inverse_mul := Matrix.nonsing_inv_mul _ (choIntegralGram_det_isUnit L g hg)
  gram_eq := by simpa using hg

/-- The ordinary integral identity algebra supplies finite and etale internally. -/
def integralCaptureUnit (g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose * L.gram * g = L.gram) : L.stableTensorUnits D A :=
  L.etaleFormalUnit D A (L.integralCapturePoint g hg)

theorem integralCaptureUnit_matrix (g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose * L.gram * g = L.gram) :
    L.unitMonoidMatrix D A (L.integralCaptureUnit D g hg).val = g :=
  L.etaleFormalMonoid_matrix D A (L.integralCapturePoint g hg)

theorem integralCaptureUnit_rho_zero (g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose * L.gram * g = L.gram) :
    L.stableTensorRhoDifference D A
      (L.integralCaptureUnit D g hg).val.val.snd = 0 :=
  L.etaleFormalUnit_rho_zero D A (L.integralCapturePoint g hg)
end LocalDensityMass.BasedLattice
