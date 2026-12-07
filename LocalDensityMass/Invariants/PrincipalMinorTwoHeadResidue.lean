import LocalDensityMass.Manuscript.Section07.TwoHeadPrincipalMinor

/-! The two-head defect criterion in the residual pairing coordinates of Proposition 7.3. -/

namespace LocalDensityMass.QuadraticDefect

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]

/-- When the residual pairing is represented by the literal trailing block, the
signed defect is at the two-head threshold precisely when that pairing is
nondegenerate. The residual space can be zero-dimensional. -/
theorem two_head_principal_minor_defect_iff_nondegenerate
    (D : DyadicBase A κ) {n : ℕ} (hn : Odd (n+1))
    (M : Matrix (Fin (n+2)) (Fin (n+2)) A) (hM : M.IsSymm)
    (hdet : IsUnit M.det) (hdiag : ∀ i, i ≠ 0 → i ≠ 1 → (2 : A) ∣ M i i)
    (ν ω : ℕ) (hν : IsDiscreteValuationRing.addVal A (M 0 0) = (ν : ℕ∞))
    (hω : IsDiscreteValuationRing.addVal A (M 1 1) = (ω : ℕ∞))
    (hνω : ν < ω) (hωe : ω < D.ramificationIndex) (ho : (ν+ω) % 2 = 1)
    {W : Type*} [AddCommGroup W] [Module κ W] (basis : Module.Basis (Fin n) κ W)
    (B : LinearMap.BilinForm κ W)
    (hB : LinearMap.BilinForm.toMatrix basis B =
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).map D.reduction) :
    exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F ((-1 : A)^((n+2)/2) * M.det)) = ((ν+ω : ℕ) : ℕ∞) ↔
      B.Nondegenerate := by
  rw [two_head_principal_minor_defect_iff (F := F) D hn M hM hdet hdiag
    ν ω hν hω hνω hωe ho, LinearMap.BilinForm.nondegenerate_iff_det_ne_zero basis,
    hB]
  let C := M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
  change IsUnit C.det ↔ (C.map D.reduction).det ≠ 0
  have hred : (C.map D.reduction).det = D.reduction C.det :=
    (RingHom.map_det D.reduction C).symm
  rw [hred]
  rw [← IsLocalRing.notMem_maximalIdeal, D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  rfl

end LocalDensityMass.QuadraticDefect
