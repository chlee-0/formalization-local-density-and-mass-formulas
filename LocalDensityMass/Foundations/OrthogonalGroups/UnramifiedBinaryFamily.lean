import LocalDensityMass.Foundations.GroupSchemes.RelativeGeometricFamily
import LocalDensityMass.Geometry.WallForm.WallBinaryFamily
import LocalDensityMass.Lattice.UnramifiedLatticeBasic

/-! The receiving Wall binary family lifts through the same
source. Its chosen relative geometric fibre is affine one-space; endpoints
retain the receiving scalar embedding and both matrix coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    [IsDomain O] [CharZero O] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {g : NaiveOrthogonal.Point (L.localEtaleLattice (O := O)).gram O}
    (B : (L.localEtaleLattice (O := O)).WallMinimumData (algebraMap A O D.uniformizer) g)

/-- The family coordinate ring carries the composed scalar map. -/
abbrev localEtaleBinaryAlgebra : Algebra A (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
  inferInstance

omit [IsAdicComplete (maximalIdeal A) A] [IsDomain O] [CharZero O] in
/-- The receiving scalar tower is the literal composition, not an identification input. -/
theorem localEtaleBinaryTower :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    IsScalarTower A O (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  infer_instance

omit [IsAdicComplete (maximalIdeal A) A] [IsDomain O] [CharZero O] in
/-- Binary smoothness and étaleness derive base-Smooth. -/
theorem localEtaleBinarySmooth :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    Algebra.Smooth A (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI : IsScalarTower A O
      (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
    L.localEtaleBinaryTower D B
  letI := WallBinaryFamily.smooth (WallBinaryFamily.upperSkew B.E) B.E
  exact Algebra.Smooth.comp A O _

/-- Entire receiving binary matrices, rebased to the naive point group. -/
def localEtaleBinaryPoint :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    NaiveOrthogonal.Point L.gram (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI : IsScalarTower A O
      (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
    L.localEtaleBinaryTower D B
  exact L.localEtalePointEquiv.symm
    (B.binaryFamilyPoint L.localEtaleLattice (algebraMap A O D.uniformizer)
      (fun h => D.uniformizer_irreducible.ne_zero
        (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))))

/-- Whole eq2a family on the same stage. -/
def localEtaleSourceBinaryFamily (m : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    (L.geometricDilatationStage D m).carrier →ₐ[A]
      B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI := L.localEtaleBinarySmooth D B
  exact L.isometryAlgebraMap D m _ (L.localEtaleBinaryPoint D B)

omit [IsDomain O] [CharZero O] in
/-- All naive coefficients agree with the receiving binary matrices. -/
theorem localEtaleSourceBinaryFamily_comparison (m : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    (L.localEtaleSourceBinaryFamily D B m).comp (L.geometricDilatationSourceCoordinateMap D m) =
      NaiveOrthogonal.lift L.gram (L.localEtaleBinaryPoint D B) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI := L.localEtaleBinarySmooth D B
  exact L.isometryAlgebraMap_comparison D m _ _

omit [IsDomain O] [CharZero O] in
/-- The receiving identity endpoint is the full identity lift. -/
theorem localEtaleSourceBinaryFamily_zero (hr : B.rank = 2) (m : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    letI : IsScalarTower A O
        (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
      L.localEtaleBinaryTower D B
    ((B.binaryZeroEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer) hr).restrictScalars A).comp
      (L.localEtaleSourceBinaryFamily D B m) = L.isometryAlgebraMap D m O 1 := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI : IsScalarTower A O
      (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
    L.localEtaleBinaryTower D B
  letI := L.localEtaleBinarySmooth D B
  rw [localEtaleSourceBinaryFamily, isometryAlgebraMap_natural]
  congr 1
  have h := B.binaryFamily_zero L.localEtaleLattice (algebraMap A O D.uniformizer)
    (fun h => D.uniformizer_irreducible.ne_zero
      (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) hr
  apply (L.localEtalePointEquiv (O := O)).injective
  rw [map_one]
  have he : L.localEtalePointEquiv
      (NaiveOrthogonal.Point.mapHom L.gram
        ((B.binaryZeroEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer) hr).restrictScalars A)
        (L.localEtaleBinaryPoint D B)) =
      NaiveOrthogonal.Point.mapHom L.localEtaleLattice.gram
        (B.binaryZeroEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer) hr)
        (B.binaryFamilyPoint L.localEtaleLattice (algebraMap A O D.uniformizer)
          (fun h => D.uniformizer_irreducible.ne_zero
            (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm)))) := by
    apply NaiveOrthogonal.Point.matrix_injective L.localEtaleLattice.gram
    rfl
  exact he.trans h

omit [IsDomain O] [CharZero O] in
/-- The receiving block endpoint is the same full evaluation. -/
theorem localEtaleSourceBinaryFamily_one (m : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := L.localEtaleBinaryAlgebra D B
    letI : IsScalarTower A O
        (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
      L.localEtaleBinaryTower D B
    ((B.binaryOneEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer)).restrictScalars A).comp
      (L.localEtaleSourceBinaryFamily D B m) =
      L.isometryAlgebraMap D m O
        (L.localEtalePointEquiv.symm (B.point L.localEtaleLattice (algebraMap A O D.uniformizer)
          (fun h => D.uniformizer_irreducible.ne_zero
            (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))))) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI : IsScalarTower A O
      (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
    L.localEtaleBinaryTower D B
  letI := L.localEtaleBinarySmooth D B
  rw [localEtaleSourceBinaryFamily, isometryAlgebraMap_natural]
  congr 1
  apply (L.localEtalePointEquiv (O := O)).injective
  rw [MulEquiv.apply_symm_apply]
  have he : L.localEtalePointEquiv
      (NaiveOrthogonal.Point.mapHom L.gram
        ((B.binaryOneEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer)).restrictScalars A)
        (L.localEtaleBinaryPoint D B)) =
      NaiveOrthogonal.Point.mapHom L.localEtaleLattice.gram
        (B.binaryOneEvaluation L.localEtaleLattice (algebraMap A O D.uniformizer))
        (B.binaryFamilyPoint L.localEtaleLattice (algebraMap A O D.uniformizer)
          (fun h => D.uniformizer_irreducible.ne_zero
            (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm)))) := by
    apply NaiveOrthogonal.Point.matrix_injective L.localEtaleLattice.gram
    rfl
  exact he.trans (B.binaryFamily_one L.localEtaleLattice (algebraMap A O D.uniformizer) _)

omit [IsAdicComplete (maximalIdeal A) A] [IsDomain O] [CharZero O] in
/-- The same chosen relative residue fibre is integral affine one-space. -/
theorem localEtaleBinaryRelative_integral (hr : B.rank = 2) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ ρ : O →ₐ[A] AlgebraicClosure κ,
      IsIntegral (relativeGeometricFiber O
        (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) ρ.toRingHom) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Algebra O (AlgebraicClosure κ) := ρ.toAlgebra
  have hp : ρ (algebraMap A O D.uniformizer) = 0 := by
    rw [ρ.commutes]
    change algebraMap κ (AlgebraicClosure κ) (D.reduction D.uniformizer) = 0
    rw [D.reduction_uniformizer, map_zero]
  exact WallBinaryFamily.fiber_integral _ _
    (WallBinaryFamily.upperSkew_scalar_zero ρ.toRingHom _ hp B.E (B.binary_shape hr).1
      (fun r s h => ((B.binary_shape hr).2 r s h).1))
    (B.binarySkew_unit L.localEtaleLattice (algebraMap A O D.uniformizer) hr)

omit [IsDomain O] [CharZero O] in
/-- The receiving binary factor has the same geometric component as
identity, along its chosen relative fibre and source endpoints. -/
theorem localEtaleBinary_identity_component (hr : B.rank = 2) (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ O ρ
        (L.isometryAlgebraMap D m O (L.localEtalePointEquiv.symm
          (B.point L.localEtaleLattice (algebraMap A O D.uniformizer)
            (fun h => D.uniformizer_irreducible.ne_zero
              (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm)))))) z) =
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ O ρ (L.isometryAlgebraMap D m O 1) z) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ z
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := L.localEtaleBinaryAlgebra D B
  letI : IsScalarTower A O
      (B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)) :=
    L.localEtaleBinaryTower D B
  let S := B.BinaryRing L.localEtaleLattice (algebraMap A O D.uniformizer)
  letI : IsIntegral (relativeGeometricFiber O S ρ.toRingHom) := L.localEtaleBinaryRelative_integral D B hr ρ
  let familyMap := L.localEtaleSourceBinaryFamily D B m
  let f := relativeGeometricFamily D (L.geometricDilatationStage D m).carrier O S ρ familyMap
  have he := scheme_connectedFamily_classes f
    (relativeGeometricEvaluation O S ρ.toRingHom (B.binaryOneEvaluation L.localEtaleLattice _) z)
    (relativeGeometricEvaluation O S ρ.toRingHom (B.binaryZeroEvaluation L.localEtaleLattice _ hr) z)
  have h1 := relativeGeometricFamily_evaluation D (L.geometricDilatationStage D m).carrier O S
    ρ familyMap (B.binaryOneEvaluation L.localEtaleLattice _)
  have h0 := relativeGeometricFamily_evaluation D (L.geometricDilatationStage D m).carrier O S
    ρ familyMap (B.binaryZeroEvaluation L.localEtaleLattice _ hr)
  rw [L.localEtaleSourceBinaryFamily_one D B m] at h1
  rw [L.localEtaleSourceBinaryFamily_zero D B hr m] at h0
  have e1 := congrArg (fun h => L.geometricComponentClass D m (h z)) h1
  have e0 := congrArg (fun h => L.geometricComponentClass D m (h z)) h0
  simp only [Scheme.Hom.comp_apply] at e1 e0
  exact e1.symm.trans (he.trans e0)
end LocalDensityMass.BasedLattice
