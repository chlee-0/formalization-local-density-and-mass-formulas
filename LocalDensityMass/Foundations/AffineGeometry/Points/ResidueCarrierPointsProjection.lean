import LocalDensityMass.Foundations.AffineGeometry.Points.ResidueCarrierPointsBasic

/-! Entire carrier projection of the same named residue point equivalence. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing T] [Algebra κ T]

/-- The same named residue point equivalence retains the entire carrier inclusion. -/
theorem residueCarrierPointsMulEquiv_firstProjection (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    (L.residueCarrierPointsMulEquiv D m p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
          L.componentResidueRing D m).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.pointsMulEquiv_firstProjection (A := A) (k := κ)
    (L.geometricDilatationStage D m).carrier p

end LocalDensityMass.BasedLattice
