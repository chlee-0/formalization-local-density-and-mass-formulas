import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelDivisibilityBasic

/-! The same Z_i has its exact unsaturated unramified tensor image.
Local fields, residue structures and squared bases are constructed. -/
noncomputable section
open Module TensorProduct IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The kernel inclusion into the whole lattice. -/
def quadraticKernelAmbient (i : ℕ) : Submodule A (Fin n → A) :=
  (L.quadraticKernel D i).map (L.normLattice D.uniformizer i).subtype

variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

/-- Receiving Z_i, with the same mapped Gram/uniformizer and local residue field. -/
def localEtaleQuadraticKernelAmbient (i : ℕ) : Submodule O (Fin n → O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  exact (L.localEtaleLattice (O := O)).quadraticKernelAmbient (D.localEtaleBase O) i

end LocalDensityMass.BasedLattice
