import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents
import LocalDensityMass.Geometry.Smoothening.SmoothResiduePointCompatibility

/-! The same universal reflection family on the special fibre.
Receiving algebras may be nonreduced. This does not identify its residual
quadratic action, compute d(phi), or prove smoothness of phi. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m i : ℕ)
  {T : Type u} [CommRing T] [Algebra κ T]

local notation "S" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pReflection" => L.reflectionMatrixPoint D.uniformizer i
  D.uniformizer_irreducible.ne_zero
  (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero)
local instance reflectionParameterSmooth : Algebra.Smooth A S :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Whole special-fibre coordinates of the same retained smooth integral family.
No reducedness, field, smoothness or flatness premise is imposed on T. -/
def reflectionResidueFamilyCoordinates
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  exact L.smoothResidueEvaluation D m τ pReflection

/-- Every tensor coefficient is the evaluation of the reflectionFamilyAlgebraMap, before any field-point specialization. -/
theorem reflectionResidueFamilyCoordinates_tmul
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) (a : κ)
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ (a ⊗ₜ[A] r) =
      algebraMap κ T a * τ (L.reflectionFamilyAlgebraMap D m i r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  exact L.smoothResidueEvaluation_tmul D m τ pReflection a r

/-- The family point lands in same componentResidueObject, with the
retained point law rather than an independent receiving model. -/
def reflectionResidueFamilyPoint
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ)
      (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact L.smoothResiduePointHom D S m τ pReflection

/-- The entire family point has exactly the named residue coordinates. -/
theorem reflectionResidueFamilyPoint_coordinates
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ)
      (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i) τ =
      AffineEtaleReduction.affineMap
        (L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact L.smoothResiduePointHom_coordinates D S m τ pReflection

end LocalDensityMass.BasedLattice
