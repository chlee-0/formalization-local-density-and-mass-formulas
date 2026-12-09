import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupOperationsBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphism
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSchemeOperations
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentComparisonCoordinates

/-! Entire residue coordinate group-operation diagrams for the same
comparison and retained source and invariant-target groups. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire counit diagram follows from field-point unit coordinates and
faithful base-field scalars, with no unit-law certificate. -/
theorem residueComponentCoordinateMap_counit (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    (L.residueGroupCounit D m).comp (L.residueComponentCoordinateMap D m) =
      L.invariantComponentCounit D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  have hp := (L.residueFieldComponentPointHom D m).map_one
  have hc := congrArg (fun f => f.comp (L.residueComponentCoordinateMap D m))
    (AffineEtaleReduction.coordinates_one (A := κ) (L.componentResidueRing D m)
      (T := AlgebraicClosure κ))
  have hp := (L.residueFieldComponentPointHom_comparison D m 1).symm.trans hp
  have hp := hc.symm.trans hp
  change ((Algebra.ofId κ (AlgebraicClosure κ)).comp (L.residueGroupCounit D m)).comp
    (L.residueComponentCoordinateMap D m) =
      (Algebra.ofId κ (AlgebraicClosure κ)).comp (L.invariantComponentCounit D m) at hp
  apply AlgHom.ext
  intro f
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  exact AlgHom.congr_fun hp f

/-- Entire inverse diagram is reflected from all field-point inverse laws. -/
theorem residueComponentCoordinateMap_coinverse (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    (L.residueGroupCoinverse D m).comp (L.residueComponentCoordinateMap D m) =
      (L.residueComponentCoordinateMap D m).comp (L.invariantComponentInverse D m).toAlgHom := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier := inferInstance
  letI : Algebra.FiniteType κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) :=
    Algebra.FiniteType.baseChange (R := A) (A := (L.geometricDilatationStage D m).carrier) κ
  letI : Algebra.FiniteType κ (L.componentResidueRing D m) := inferInstance
  apply ComponentAffine.coinverse_of_fieldPoints (L.invariantScalarExtensionEquiv D m)
  intro p
  have hp := (L.residueFieldComponentPointHom D m).map_inv p
  exact (L.residueFieldComponentPointHom_comparison D m p⁻¹).symm.trans
    (hp.trans (congrArg Inv.inv (L.residueFieldComponentPointHom_comparison D m p)))

/-- Entire product diagram, on the full tensor square, follows by faithful
field-point detection from the hom and the same descended comparison. -/
theorem residueComponentCoordinateMap_comultiplication (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
    (L.residueGroupComultiplication D m).comp (L.residueComponentCoordinateMap D m) =
      (Algebra.TensorProduct.map (L.residueComponentCoordinateMap D m)
        (L.residueComponentCoordinateMap D m)).comp (L.invariantComponentComultiplication D m) := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier := inferInstance
  letI : Algebra.FiniteType κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) :=
    Algebra.FiniteType.baseChange (R := A) (A := (L.geometricDilatationStage D m).carrier) κ
  letI : Algebra.FiniteType κ (L.componentResidueRing D m) := inferInstance
  apply ComponentAffine.comultiplication_of_fieldPoints (L.invariantScalarExtensionEquiv D m)
  intro p q
  have hp := (L.residueFieldComponentPointHom D m).map_mul p q
  exact (L.residueFieldComponentPointHom_comparison D m (p * q)).symm.trans
    (hp.trans (congrArg₂
      (fun f g : L.invariantComponentAlgebra D m →ₐ[κ] AlgebraicClosure κ => f * g)
      (L.residueFieldComponentPointHom_comparison D m p)
      (L.residueFieldComponentPointHom_comparison D m q)))

/-- The same descended comparison is a categorical group morphism.
All full coordinate and retained operation inputs are derived above or earlier. -/
theorem residueComponentGroupMap_isMonHom (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    IsMonHom (L.residueComponentGroupMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  apply ComponentAffine.isMonHom_from_coordinates (L.residueComponentCoordinateMap D m)
    (L.invariantComponentCounit D m) (L.invariantComponentComultiplication D m)
  · exact L.componentTargetGroup_unit D m
  · exact L.componentTargetGroup_multiplication_tensor D m
  · exact L.residueComponentCoordinateMap_counit D m
  · exact L.residueComponentCoordinateMap_comultiplication D m

/-- Entire comparison unit diagram. -/
theorem residueComponentGroupMap_unit (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    η[L.componentResidueObject D m] ≫ L.residueComponentGroupMap D m =
      η[L.componentTargetObject D m] := by
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI := L.residueComponentGroupMap_isMonHom D m
  exact IsMonHom.one_hom _

/-- Entire comparison product diagram, with both full factors. -/
theorem residueComponentGroupMap_multiplication (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    μ[L.componentResidueObject D m] ≫ L.residueComponentGroupMap D m =
      (L.residueComponentGroupMap D m ⊗ₘ L.residueComponentGroupMap D m) ≫
        μ[L.componentTargetObject D m] := by
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI := L.residueComponentGroupMap_isMonHom D m
  exact IsMonHom.mul_hom _

/-- Entire comparison inverse diagram for same scheme maps. -/
theorem residueComponentGroupMap_inverse (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    ι[L.componentResidueObject D m] ≫ L.residueComponentGroupMap D m =
      L.residueComponentGroupMap D m ≫ ι[L.componentTargetObject D m] := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  apply ComponentAffine.inverse_from_coordinates (L.residueComponentCoordinateMap D m)
    (L.invariantComponentInverse D m).toAlgHom
  · exact L.componentTargetGroup_inverse D m
  · exact L.residueComponentCoordinateMap_coinverse D m

/-- Postcomposition by same comparison is a group hom on all κ-schemes,
with no affine/smooth/finite-type/reducedness restriction on a test scheme. -/
def residueComponentSchemePointsMap (m : ℕ) (X : Over (Spec (.of κ))) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    (X ⟶ L.componentResidueObject D m) →* (X ⟶ L.componentTargetObject D m) := by
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI := L.residueComponentGroupMap_isMonHom D m
  exact {
    toFun p := p ≫ L.residueComponentGroupMap D m
    map_one' := MonObj.one_comp (L.residueComponentGroupMap D m)
    map_mul' p q := MonObj.mul_comp p q (L.residueComponentGroupMap D m) }

/-- All ordinary scalar-algebra point coordinates are the descended θ. -/
theorem residueComponentSchemePointsMap_coordinates (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI := L.componentResidueRingAlgebra D m
    AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
      (L.residueComponentSchemePointsMap D m (AffineEtaleReduction.affine (A := κ) T) p) =
        (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p).comp
          (L.residueComponentCoordinateMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  exact ComponentAffine.coordinates_postcompose p (L.residueComponentCoordinateMap D m)

/-- Whole scheme-test naturality retains the literal comparison map. -/
theorem residueComponentSchemePointsMap_natural (m : ℕ) {X Y : Over (Spec (.of κ))}
    (f : X ⟶ Y) (p : Y ⟶ L.componentResidueObject D m) :
    L.residueComponentSchemePointsMap D m X (f ≫ p) =
      f ≫ L.residueComponentSchemePointsMap D m Y p := by
  change (f ≫ p) ≫ L.residueComponentGroupMap D m = f ≫ p ≫ L.residueComponentGroupMap D m
  exact Category.assoc _ _ _

end LocalDensityMass.BasedLattice
