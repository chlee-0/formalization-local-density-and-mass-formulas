import LocalDensityMass.Foundations.Representations.Stabilization

/-! Same stabilized maps of Cho3.13/3.16, with image supplied internally.
No arbitrary receiver,polynomial representability,Smoothness or model comparison is asserted. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Psi restricted to stabilized domain and its entire image. -/
def stablePsi : L.stableEnd D →ₗ[A] L.stableForms D :=
  (L.initialPsi.comp (L.stableEnd D).toSubmodule.subtype).codRestrict
    (L.stableForms D) (fun X => ⟨X.val,X.property,rfl⟩)

/-- Whole Htilde is internally the psi image, not a caller surjectivity certificate. -/
theorem stablePsi_surjective : Function.Surjective (L.stablePsi D) := by
  intro C
  obtain ⟨X,hX,hXC⟩ := C.property
  refine ⟨⟨X,hX⟩,?_⟩
  apply Subtype.ext
  exact hXC

/-- Source phi on Ttilde has its internally proved Htilde codomain. -/
def stablePhi (X : L.stableEnd D) : L.stableForms D :=
  ⟨L.initialPhi X.val,L.stableEnd_phi_mem D X.property⟩

/-- Rho(1+X)-h in Htilde coordinates; rho itself lands in h+Htilde. -/
def stableRhoDifference (X : L.stableEnd D) : L.stableForms D :=
  L.stablePhi D X+L.stablePsi D X

/-- Whole Gram equation, with h Gram H rather than polar2H. -/
theorem stableRhoDifference_matrix (X : L.stableEnd D) :
    (L.stableRhoDifference D X).val.val.val=
      (1+X.val.val).transpose*L.gram*(1+X.val.val)-L.gram := by
  change X.val.val.transpose*L.gram*X.val.val+
    (L.gram*X.val.val+X.val.val.transpose*L.gram)=_
  simp only [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one]
  abel
/-- Restore the fixed h and the whole source rho matrix. -/
theorem stableRho_matrix (X : L.stableEnd D) :
    L.gram+(L.stableRhoDifference D X).val.val.val=
      (1+X.val.val).transpose*L.gram*(1+X.val.val) := by
  rw [L.stableRhoDifference_matrix D X]
  abel
end LocalDensityMass.BasedLattice
