import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Geometry.Residual.UnramifiedResidualQuotient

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

/-- Check only the inherited ring structure, before any dependent point carrier. -/
theorem literalResidueRing :
    @Field.toCommRing (ResidueField O) (ResidueField.field (R := O)) =
      (inferInstance : CommRing (ResidueField O)) := rfl

/-- Symmetry on an abstract vector in the same canonical residual module.
This definition does not identify that vector with the reflection vector. -/
noncomputable def literalConstructor (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    ∀ (w : (ResidueField O) ⊗[κ] L.Residual D i),
      ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) w ≠ 0 →
      ↥(@QuadraticOrthogonal.pointGroup κ (L.Residual D i)
        _ _ (L.residualModule D i) _ _
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        (ResidueField O) _ (D.localEtaleResidueMap (O := O)).toAlgebra) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro w hw
  exact @QuadraticOrthogonal.symmetryPoint κ (L.Residual D i) (ResidueField O)
    _ _ (L.residualModule D i) _ _
    (D.localEtaleResidueMap (O := O)).toAlgebra _ _
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw

end LocalDensityMass.BasedLattice
