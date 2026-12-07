import LocalDensityMass.Geometry.Components.ComponentSchemes.ConstantComponentAlgebraCore
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore
import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints

/-! The constant finite group scheme of the same component
group is isomorphic to the target, including all scheme tests and Pi. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance constantSchemeGeometricGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance constantSchemeComponentGroup : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m
local instance constantSchemeComponentFinite : Finite (L.geometricComponentGroup D m) :=
  L.componentGroup_finite D m
local instance constantSchemeComponentFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance constantSchemeComponentDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance constantSchemeTargetGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m

local instance constantSchemeAffineTargetGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Spec of residue-field functions, with its finite-group Hopf law. -/
def constantComponentGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
  FiniteFunctionGroup.schemeGroup
local instance constantSchemeFunctionGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
  L.constantComponentGroup D m

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The extracted target counit equals the entire counit. -/
theorem constantTarget_counit :
    AffineEtaleReduction.counit (A := κ) (L.invariantComponentAlgebra D m) =
      L.invariantComponentCounit D m := by
  have h := (ComponentAffine.extracted_counit (B := L.invariantComponentAlgebra D m)).symm.trans
    (L.componentTargetGroup_unit D m)
  change Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := κ)
    (L.invariantComponentAlgebra D m)).toRingHom) =
    Spec.map (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom) at h
  have he := Spec.map_injective h
  apply AlgHom.ext
  intro f
  exact congrArg (fun φ : CommRingCat.of (L.invariantComponentAlgebra D m) ⟶ CommRingCat.of κ => φ f) he

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The extracted target comultiplication is the entire tensor map. -/
theorem constantTarget_comultiplication :
    AffineEtaleReduction.comultiplication (A := κ) (L.invariantComponentAlgebra D m) =
      L.invariantComponentComultiplication D m := by
  have h := (ComponentAffine.extracted_comultiplication (B := L.invariantComponentAlgebra D m)).symm.trans
    (L.componentTargetGroup_multiplication_tensor D m)
  have he := congrArg (AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)) h
  rw [AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_affineMap] at he
  exact he

/-- The component scheme is isomorphic over κ to the constant scheme of its finite component group. -/
def constantComponentSchemeIso
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) ≅
      L.componentTargetObject D m :=
  ComponentAffine.algebraIso (L.constantComponentAlgEquiv D m hm)

/-- The isomorphism to the constant component scheme preserves the unit and multiplication. -/
theorem constantComponentSchemeIso_isMonHom
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsMonHom (L.constantComponentSchemeIso D m hm).hom := by
  apply FiniteFunctionGroup.isMonHom_of_evaluations (L.constantComponentCoordinates D m hm)
  · rw [L.constantTarget_counit]
    exact L.constantComponentCoordinates_counit D m hm
  · rw [L.constantTarget_comultiplication]
    exact L.constantComponentCoordinates_product D m hm

/-- The inverse isomorphism to the constant component scheme preserves the unit
and multiplication. -/
theorem constantComponentSchemeIso_inv_isMonHom
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsMonHom (L.constantComponentSchemeIso D m hm).inv := by
  letI := L.constantComponentSchemeIso_isMonHom D m hm
  infer_instance

/-- Every scheme test obtains the same true group equivalence. No test smoothness is assumed. -/
def constantComponentSchemePoints
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (X : Over (Spec (.of κ))) :
    (X ⟶ AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) ≃*
      (X ⟶ L.componentTargetObject D m) := by
  letI := L.constantComponentSchemeIso_isMonHom D m hm
  exact ScalarFiber.postIsoPoints (L.constantComponentSchemeIso D m hm) X

/-- All-test equivalences retain literal scheme precomposition. -/
theorem constantComponentSchemePoints_natural
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    {X Y : Over (Spec (.of κ))} (f : X ⟶ Y)
    (p : Y ⟶ AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :
    L.constantComponentSchemePoints D m hm X (f ≫ p) =
      f ≫ L.constantComponentSchemePoints D m hm Y p := by
  change (f ≫ p) ≫ (L.constantComponentSchemeIso D m hm).hom =
    f ≫ (p ≫ (L.constantComponentSchemeIso D m hm).hom)
  exact Category.assoc _ _ _

local instance constantSchemeResidueRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance constantSchemeResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance constantSchemeResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m

/-- Constant-coordinate Π map, retaining the whole residue algebra. -/
def constantComponentPiCoordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.geometricComponentGroup D m → κ) →ₐ[κ] L.componentResidueRing D m :=
  (L.residueComponentCoordinateMap D m).comp (L.constantComponentAlgEquiv D m hm).symm.toAlgHom

/-- Entire coordinate comparison square with the same Π inclusion. -/
theorem constantComponentPiCoordinates_square
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.constantComponentPiCoordinates D m hm).comp (L.constantComponentAlgEquiv D m hm).toAlgHom =
      L.residueComponentCoordinateMap D m := by
  apply AlgHom.ext
  intro f
  change L.residueComponentCoordinateMap D m
    ((L.constantComponentAlgEquiv D m hm).symm (L.constantComponentAlgEquiv D m hm f)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Group map to the constant scheme, using the Π and inverse iso. -/
def constantComponentPi
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.componentResidueObject D m ⟶
      AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) :=
  L.residueComponentGroupMap D m ≫ (L.constantComponentSchemeIso D m hm).inv

/-- The entire Π scheme square, including base-scalars. -/
theorem constantComponentPi_square
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.constantComponentPi D m hm ≫ (L.constantComponentSchemeIso D m hm).hom =
      L.residueComponentGroupMap D m := by
  rw [constantComponentPi, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- All constant Π coefficients agree with the residue map. -/
theorem constantComponentPi_coordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.constantComponentPi D m hm = AffineEtaleReduction.affineMap (L.constantComponentPiCoordinates D m hm) := by
  change AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m) ≫
    AffineEtaleReduction.affineMap (L.constantComponentAlgEquiv D m hm).symm.toAlgHom = _
  rw [← AffineEtaleReduction.affineMap_comp]
  rfl

/-- The same Π map to the constant scheme is a group morphism. -/
theorem constantComponentPi_isMonHom
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsMonHom (L.constantComponentPi D m hm) := by
  letI := L.residueComponentGroupMap_isMonHom D m
  letI := L.constantComponentSchemeIso_inv_isMonHom D m hm
  exact CategoryTheory.instIsMonHomComp _ _
end LocalDensityMass.BasedLattice
