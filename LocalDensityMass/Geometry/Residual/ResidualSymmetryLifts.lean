import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FullResidualReflections

/-! Every nonzero-norm residual direction has a unit-norm
integral lift. Full symmetry points and product values are retained. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
omit [IsAdicComplete (maximalIdeal A) A] in
/-- Quotient surjectivity gives every receiving residual vector. -/
theorem localEtaleResidualReflectionVector_surjective (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    Function.Surjective (L.localEtaleResidualReflectionVector D (O := O) i) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro w
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    (L.localEtaleResidualEquiv D (O := O) i w)
  refine ⟨v, ?_⟩
  change (L.localEtaleResidualEquiv D (O := O) i).symm (Submodule.Quotient.mk v) = w
  rw [hv, LinearEquiv.symm_apply_apply]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The normalized integral quadratic value reduces to the entire
receiving scalar quadratic value of the reflection vector. -/
theorem localEtaleResidualReflectionVector_quadratic (i : ℕ) :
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
    ∀ v : native.normLattice dn.uniformizer i,
      ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)
        (L.localEtaleResidualReflectionVector D i v) =
          residue O (native.integralQValue dn.uniformizer i v) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v
  rw [← L.localEtaleResidualQuadratic_apply]
  change native.residualQuadratic dn i
    ((L.localEtaleResidualEquiv D (O := O) i)
      ((L.localEtaleResidualEquiv D (O := O) i).symm (Submodule.Quotient.mk v))) = _
  rw [LinearEquiv.apply_symm_apply, native.residualQuadratic_mk]
  rfl

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Every receiving residual direction of nonzero Q has an integral
preimage with unit normalized norm. No lift, density or model certificate. -/
theorem localEtaleResidualReflectionVector_unit_lift (i : ℕ) :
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
    ∀ w : (ResidueField O) ⊗[κ] L.Residual D i,
      ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) w ≠ 0 →
      ∃ v : native.normLattice dn.uniformizer i,
        IsUnit (native.integralQValue dn.uniformizer i v) ∧
          L.localEtaleResidualReflectionVector D i v = w := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn w hw
  obtain ⟨v, hv⟩ := L.localEtaleResidualReflectionVector_surjective D (O := O) i w
  refine ⟨v, ?_, hv⟩
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← L.localEtaleResidualReflectionVector_quadratic D i v, hv]
  exact hw

set_option maxRecDepth 1024 in
omit [IsAdicComplete (maximalIdeal A) A] in
/-- Full point values are exactly the independent eq5a symmetry of the
residual vector, not merely an action on chosen basis vectors. -/
theorem localEtaleResidualSymmetryPoint_eq_independent (i : ℕ) :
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
    ∀ (v : native.normLattice dn.uniformizer i) (hv : IsUnit (native.integralQValue dn.uniformizer i v)),
      L.localEtaleResidualSymmetryPoint (O := O) D i v hv =
        QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (L.localEtaleResidualReflectionVector (O := O) D i v)
          (L.localEtaleResidualReflectionVector_ne_zero (O := O) D i v hv) := by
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
  apply QuadraticOrthogonal.point_ext_action
  intro z
  rw [L.localEtaleResidualSymmetryPoint_action, L.localEtaleResidualSymmetryIsometry_apply,
    QuadraticOrthogonal.symmetryPoint_action]
end LocalDensityMass.BasedLattice
