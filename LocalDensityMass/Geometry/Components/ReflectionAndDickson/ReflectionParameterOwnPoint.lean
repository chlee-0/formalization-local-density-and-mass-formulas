import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameter
import LocalDensityMass.Geometry.Residual.ResidualSymmetryPoint

/-! Form the same point from alpha before a dependent q-output application
applies it. The entire identity to the point is retained. -/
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
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Thin accessor with alpha as input. It keeps the entire point. -/
def reflectionParameterOwnPoint (α : R →ₐ[A] O) :
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  let p := (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero).map α
  let v := L.localEtaleNormEquiv D i p.vector
  let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
    rw [L.localEtaleNormEquiv_normalized]
    exact p.norm_eq ▸ p.normUnit.isUnit
  exact L.schemeResidualSymmetryPoint (O := O) D i v hv

/-- Whole identity to the same literal point; not a scalar dictionary identification. -/
theorem reflectionParameterOwnPoint_eq (α : R →ₐ[A] O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let p := (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero).map α
    let v := L.localEtaleNormEquiv D i p.vector
    let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
        rw [L.localEtaleNormEquiv_normalized]
        exact p.norm_eq ▸ p.normUnit.isUnit
    L.reflectionParameterOwnPoint (O := O) D i α =
      L.schemeResidualSymmetryPoint (O := O) D i v hv := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro p v hv
  rfl

end LocalDensityMass.BasedLattice
