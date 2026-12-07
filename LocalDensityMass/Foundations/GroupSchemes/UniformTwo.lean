import LocalDensityMass.Foundations.GroupSchemes.InitialForms

/-! Explicit orthogonal lower-lattice identities for Cho2016 Theorem3.12.
No stage-chain or stabilization statement is supplied by these two identities. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Same source cross term on the adjoint square, without cancellation of2 in A. -/
theorem initialPsi_adjoint_square (X : L.initialEnd) :
    L.initialPsi (L.initialAdjoint X*X)=
      (2 : A) • L.initialPhi X := by
  have hs : L.initialPhi X+L.initialPhi X+
        L.initialPsi (L.initialAdjoint X*X)=
      L.initialPhi X+L.initialPhi X+
        (L.initialPhi X+L.initialPhi X) := by
    calc
      _=L.initialPhi (X+X) := (L.initialPhi_add X X).symm
      _=((2:A)*(2:A)) • L.initialPhi X := by
        simpa only [two_smul] using L.initialPhi_smul (2:A) X
      _=L.initialPhi X+L.initialPhi X+
          (L.initialPhi X+L.initialPhi X) := by
        simp only [mul_smul,two_smul]
  have hc : L.initialPsi (L.initialAdjoint X*X)=
      L.initialPhi X+L.initialPhi X := add_left_cancel hs
  simpa only [two_smul] using hc

/-- Explicit psi witness for every original2X. The witness itself lies in2T0. -/
theorem initialPhi_two_witness (X : L.initialEnd) :
    L.initialPhi ((2 : A) • X)=
      L.initialPsi ((2 : A) • (L.initialAdjoint X*X)) := by
  rw [L.initialPhi_smul,map_smul,L.initialPsi_adjoint_square,smul_smul]
end LocalDensityMass.BasedLattice
