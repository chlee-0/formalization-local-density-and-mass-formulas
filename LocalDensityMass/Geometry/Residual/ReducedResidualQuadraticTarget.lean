import LocalDensityMass.Geometry.Residual.ReducedResidualQuadraticTargetBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FullResidualReflections
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced



noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Integral reduction into reduced H_i, using the same old lift. -/
def localEtaleReducedQuadraticCoordinates (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := L.componentResidueRingAlgebra D m
    L.residualReducedQuadraticRing D i →ₐ[κ] ResidueField O := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  exact (L.localEtaleResidueEvaluation D m p).comp
    (L.residueReducedQuadraticCoordinates D m hm i)

/-- Faithful recovery retains both complete target matrix arrays. -/
theorem localEtaleReducedQuadraticCoordinates_point (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := L.componentResidueRingAlgebra D m
    L.localEtaleReducedQuadraticCoordinates D i m hm p =
      L.residualReducedQuadraticPointCoordinates D i (ResidueField O)
        (L.localEtaleQuadraticPoint D i m hm p) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  apply Ideal.Quotient.algHom_ext
  change (L.localEtaleReducedQuadraticCoordinates D i m hm p).comp
    (L.residualReducedQuadraticQuotient D i) =
      (L.residualReducedQuadraticPointCoordinates D i (ResidueField O)
        (L.localEtaleQuadraticPoint D i m hm p)).comp
          (L.residualReducedQuadraticQuotient D i)
  rw [L.residualReducedQuadraticPointCoordinates_comp]
  change ((L.localEtaleResidueEvaluation D m p).comp
    (L.residueReducedQuadraticCoordinates D m hm i)).comp
      (L.residualReducedQuadraticQuotient D i) = _
  rw [AlgHom.comp_assoc, L.residueReducedQuadraticCoordinates_comp D m hm i]
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).symm_apply_apply _ |>.symm

/-- Literal reduced-target reflection coordinates, with faithful full matrix recovery. -/
theorem localEtaleReducedReflection_own (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.localEtaleReducedQuadraticCoordinates D i m hm
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v _hv)) =
      L.residualReducedQuadraticPointCoordinates D i (ResidueField O)
        (L.localEtaleResidualSymmetryPoint D i v _hv) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro native dn v hv
  rw [L.localEtaleReducedQuadraticCoordinates_point]
  have h := L.localEtaleReflectionQuadraticPoint_own D i m hm v hv
  rw [L.localEtaleReflectionQuadraticPoint_eq] at h
  rw [h]

/-- Literal reduced-target other reflection coordinates, with faithful full matrix recovery. -/
theorem localEtaleReducedReflection_other (i j m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (hji : j ≠ i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.localEtaleReducedQuadraticCoordinates D j m hm
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v _hv)) =
      L.residualReducedQuadraticPointCoordinates D j (ResidueField O) 1 := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
  intro native dn v hv
  rw [L.localEtaleReducedQuadraticCoordinates_point]
  have h := L.localEtaleReflectionQuadraticPoint_other D i j m hm hji v hv
  rw [L.localEtaleReflectionQuadraticPoint_eq] at h
  rw [h]

end LocalDensityMass.BasedLattice
