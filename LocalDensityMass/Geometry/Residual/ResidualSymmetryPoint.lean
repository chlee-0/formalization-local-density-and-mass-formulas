import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FullResidualReflections

/-! Typed access to the same whole quadratic symmetry point.
This does not construct a different symmetry or certify a field-family application. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Typed accessor to the exact retained symmetry point. -/
def schemeResidualSymmetryPoint (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv
  exact L.localEtaleResidualSymmetryPoint (O := O) D i v hv

/-- The entire accessor is the same point, including both arrays. -/
theorem residualSymmetryPoint_eq (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.schemeResidualSymmetryPoint (O := O) D i v _hv =
      L.localEtaleResidualSymmetryPoint (O := O) D i v _hv := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv
  rfl

end LocalDensityMass.BasedLattice
