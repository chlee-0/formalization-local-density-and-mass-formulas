import LocalDensityMass.Geometry.Residual.ResidualProduct
import LocalDensityMass.Geometry.Residual.ReducedResidualQuadraticTarget

/-! Integral and own/other reflection points of the same product H. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Product point of every integral point. -/
def localEtaleResidualProductPoint (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.componentResidueRingAlgebra D m
    AffineEtaleReduction.affine (A := κ) (ResidueField O) ⟶ L.residualProductTarget D := by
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
  letI := L.componentResidueRingAlgebra D m
  exact AffineEtaleReduction.affineMap (L.localEtaleResidueEvaluation D m p) ≫
    L.residualProductMap D m hm

/-- Every quotient action is recovered by its projection. -/
theorem localEtaleResidualProductPoint_projection (i m : ℕ)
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
    L.localEtaleResidualProductPoint D m hm p ≫ L.residualProductProjection D i =
      AffineEtaleReduction.affineMap (L.localEtaleReducedQuadraticCoordinates D i m hm p) := by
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
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  change (AffineEtaleReduction.affineMap (L.localEtaleResidueEvaluation D m p) ≫
    L.residualProductMap D m hm) ≫ L.residualProductProjection D i = _
  have h := congrArg (fun f => AffineEtaleReduction.affineMap
    (L.localEtaleResidueEvaluation D m p) ≫ f)
    (L.residualProductMap_projection D m hm i)
  exact (Category.assoc _ _ _).trans (h.trans (AffineEtaleReduction.affineMap_comp
    (L.residueReducedQuadraticCoordinates D m hm i)
    (L.localEtaleResidueEvaluation D m p)).symm)

set_option maxRecDepth 1024 in
/-- The reflection acts in its residual factor by the displayed pair of matrices. -/
theorem localEtaleResidualProductReflection_own (i m : ℕ)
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
    let z : L.residualReducedQuadraticRing D i →ₐ[κ] ResidueField O :=
      L.residualReducedQuadraticPointCoordinates D i (ResidueField O)
        (L.localEtaleResidualSymmetryPoint (O := O) D i v _hv)
    (L.localEtaleResidualProductPoint D m hm
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v _hv)) ≫ L.residualProductProjection D i) =
      AffineEtaleReduction.affineMap z := by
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
  dsimp only
  rw [L.localEtaleResidualProductPoint_projection]
  rw [L.localEtaleReducedReflection_own D i m hm v hv]

/-- The reflection acts in each other residual factor by the displayed pair of matrices. -/
theorem localEtaleResidualProductReflection_other (i j m : ℕ)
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
    (L.localEtaleResidualProductPoint D m hm
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v _hv)) ≫ L.residualProductProjection D j) =
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j (ResidueField O) 1) := by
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
  rw [L.localEtaleResidualProductPoint_projection]
  rw [L.localEtaleReducedReflection_other D i j m hm hji v hv]

end LocalDensityMass.BasedLattice
