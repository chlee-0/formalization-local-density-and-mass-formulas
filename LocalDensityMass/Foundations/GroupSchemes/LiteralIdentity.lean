import LocalDensityMass.Geometry.Residual.ResidualSymmetryPoint
import LocalDensityMass.Geometry.Residual.ResidualSymmetryLifts
import LocalDensityMass.Foundations.GroupSchemes.LiteralStructures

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

/-- The same typed point is the symmetry with its full vector and norm. -/
theorem residualSymmetryPoint_literal (i : ℕ) :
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
    ∀ (v : native.normLattice dn.uniformizer i)
      (hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    let b := L.residualQuadraticBasis D i
    let Q := L.residualQuadratic D i
    let P : Type u :=
      ↥(@QuadraticOrthogonal.pointGroup κ (L.Residual D i)
        _ _ (L.residualModule D i) _ _
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        (ResidueField O) _ (D.localEtaleResidueMap (O := O)).toAlgebra)
    let g : P :=
      L.schemeResidualSymmetryPoint (O := O) D i v hv
    let g₀ : P :=
      L.localEtaleResidualSymmetryPoint (O := O) D i v hv
    let w : (ResidueField O) ⊗[κ] L.Residual D i :=
      L.localEtaleResidualReflectionVector (O := O) D i v
    let hw : ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) w ≠ 0 :=
      L.localEtaleResidualReflectionVector_ne_zero
        (O := O) D i v hv
    let s : P := L.literalConstructor (O := O) D i w hw
    @Eq P g s := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv b Q P g g₀ w hw s
  have hAccessor : @Eq P g g₀ :=
    L.residualSymmetryPoint_eq (O := O) D i v hv
  have hIndependent : @Eq P g₀ s :=
    L.localEtaleResidualSymmetryPoint_eq_independent
      (O := O) D i v hv
  exact hAccessor.trans hIndependent

end LocalDensityMass.BasedLattice
