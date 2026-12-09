import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCompositeGroupPoints
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.FieldSchemeComponentQuotient

/-! Same residue recovery is a group isomorphism in both
 directions. All-test projections identify the old geometric comparison;
 scalar and tower group maps extend it to arbitrary further fields. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance residueRecoveryRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance residueRecoveryRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance initialResidueRecoveryGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance residueRecoveryRingGroup : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :=
  by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance residueRecoveryFiniteType : Algebra.FiniteType (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRing_finiteType D m
local instance residueRecoveryComponentGroup : _root_.Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m


local instance residueRecoveryResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance residueRecoveryResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance residueRecoveryResidueSMul : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
local instance residueRecoveryResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance residueRecoveryOldFinite : Finite (L.geometricComponents D m) := L.geometricComponents_finite D m
local instance residueRecoveryOldFintype : Fintype (L.geometricComponents D m) := Fintype.ofFinite _
local instance residueRecoveryOldDiscrete : DiscreteTopology (L.geometricComponents D m) := L.geometricComponents_discrete D m


local instance residueRecoveryResidueGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance residueRecoveryOldFieldRing : CommRing
    (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ) := Algebra.TensorProduct.instCommRing
local instance residueRecoveryOldFieldRight : Algebra (AlgebraicClosure κ)
    (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ) := Algebra.TensorProduct.rightAlgebra
local instance residueRecoveryOldFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) :=
  L.residueFieldGroup D m (AlgebraicClosure κ)

/-- The same geometric residue equivalence, retaining right field coordinates. -/
def oldResidueRecoveryEquiv :
    L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ ≃ₐ[AlgebraicClosure κ]
      L.geometricComponentRing D m :=
  ComponentRecoveryGroup.oldRight (L.residueTensorEquiv D m)

def oldResidueRecoveryIso :
    AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m) ≅
    AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ) :=
  ComponentAffine.algebraIso (L.oldResidueRecoveryEquiv D m)

/-- Two-step scalar test is EXACTLY the A-geometric scalar map. -/
theorem oldResidueRecovery_scalarMap :
    GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ) ≫
      Spec.map (CommRingCat.ofHom D.reduction) = geometricResidueMap (A := A) D := by
  change Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
    Spec.map (CommRingCat.ofHom D.reduction) = _
  rw [← Spec.map_comp]
  rfl

/-- Both pullbacks recover base-points on every test scheme. -/
def oldResidueRecoveryPoints (X : Over (Spec (.of (AlgebraicClosure κ)))) :
    (X ⟶ AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) ≃*
    (Over.mk (X.hom ≫ geometricResidueMap (A := A) D) ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (ComponentFieldGroup.tensorPoints (A := κ) (L.componentResidueRing D m) (AlgebraicClosure κ) X).trans
    (CompositeGroupPoints.points (Spec.map (CommRingCat.ofHom D.reduction))
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
      (geometricResidueMap (A := A) D) (oldResidueRecovery_scalarMap (A := A) D)
      (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
      (L.componentResidueObject D m) (L.componentResidueGroupIso D m) X)

/-- The entire residue-group inverse retains integral coordinates. -/
theorem residueGroupIso_projection :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.componentResidueGroupIso D m).inv.left ≫
      pullback.fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (Spec.map (CommRingCat.ofHom D.reduction)) =
    Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
      (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ ((L.geometricDilatationStage D m).carrier ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  change (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.commRight A κ (L.geometricDilatationStage D m).carrier).symm.toRingHom) ≫
      (pullbackSpecIso A (L.geometricDilatationStage D m).carrier κ).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1

/-- Every recovered residue test keeps its full first A-projection. -/
theorem oldResidueRecoveryPoints_left (X : Over (Spec (.of (AlgebraicClosure κ))))
    (p : X ⟶ AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.oldResidueRecoveryPoints D m X p).left = p.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        L.componentResidueRing D m →+* L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) ≫
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change 𝟙 X.left ≫
    (((ComponentFieldGroup.tensorPoints (A := κ) (L.componentResidueRing D m)
      (AlgebraicClosure κ) X p).left ≫ (L.componentResidueGroupIso D m).inv.left) ≫
      pullback.fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (Spec.map (CommRingCat.ofHom D.reduction))) = _
  rw [Category.id_comp, ComponentFieldGroup.tensorPoints_left]
  let u : X.left ⟶ (L.componentResidueObject D m).left :=
    p.left ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      L.componentResidueRing D m →+* L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ))
  have h := congrArg (fun f => u ≫ f) (L.residueGroupIso_projection D m)
  exact (Category.assoc u (L.componentResidueGroupIso D m).inv.left
    (pullback.fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom D.reduction)))).trans
    (h.trans (Category.assoc p.left _ _))

/-- Whole integral projection of same old geometric recovery. -/
theorem oldResidueRecoveryIso_projection :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (L.oldResidueRecoveryIso D m).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        L.componentResidueRing D m →+* L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) ≫
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        (L.geometricDilatationStage D m).carrier →+* L.geometricComponentRing D m)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  change Spec.map (CommRingCat.ofHom (L.oldResidueRecoveryEquiv D m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      L.componentResidueRing D m →+* L.componentResidueRing D m ⊗[κ] AlgebraicClosure κ)) ≫
    Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
      (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  change L.residueTensorEquiv D m (1 ⊗ₜ[κ] (1 ⊗ₜ[A] r)) = r ⊗ₜ[A] 1
  rw [residueTensorEquiv_tmul, map_one, one_mul]

/-- All-test point MulEquivs identify the same old recovery hom. -/
theorem oldResidueRecoveryPoints_square (X : Over (Spec (.of (AlgebraicClosure κ))))
    (p : X ⟶ AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.oldResidueRecoveryPoints D m X (p ≫ (L.oldResidueRecoveryIso D m).hom) =
      ComponentFieldGroup.tensorPoints (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ) X p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply Over.OverMorphism.ext
  have hl := L.oldResidueRecoveryPoints_left D m X (p ≫ (L.oldResidueRecoveryIso D m).hom)
  have hr := ComponentFieldGroup.tensorPoints_left (A := A)
    (R := (L.geometricDilatationStage D m).carrier) (K := AlgebraicClosure κ) X p
  have hp := congrArg (fun f => p.left ≫ f) (L.oldResidueRecoveryIso_projection D m)
  simp only [Over.comp_left, Category.assoc] at hl
  exact hl.trans (hp.trans hr.symm)

/-- Whole group products agree for retained old source and residue fibre groups. -/
theorem oldResidueRecoveryPoints_mul (X : Over (Spec (.of (AlgebraicClosure κ))))
    (p q : X ⟶ AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :
    (p*q) ≫ (L.oldResidueRecoveryIso D m).hom =
      (p ≫ (L.oldResidueRecoveryIso D m).hom) * (q ≫ (L.oldResidueRecoveryIso D m).hom) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : Algebra (AlgebraicClosure κ)
      ((L.geometricDilatationStage D m).carrier ⊗[A] AlgebraicClosure κ) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      ((L.geometricDilatationStage D m).carrier ⊗[A] AlgebraicClosure κ)) :=
    GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
  apply (L.oldResidueRecoveryPoints D m X).injective
  rw [oldResidueRecoveryPoints_square, (L.oldResidueRecoveryPoints D m X).map_mul,
    oldResidueRecoveryPoints_square, oldResidueRecoveryPoints_square]
  exact (ComponentFieldGroup.tensorPoints (A := A) (L.geometricDilatationStage D m).carrier
    (AlgebraicClosure κ) X).map_mul p q

/-- Categorical old recovery hom, without replacing either group structure. -/
theorem oldResidueRecoveryIso_isMonHom : IsMonHom (L.oldResidueRecoveryIso D m).hom where
  one_hom := by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : Algebra (AlgebraicClosure κ)
        ((L.geometricDilatationStage D m).carrier ⊗[A] AlgebraicClosure κ) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
        ((L.geometricDilatationStage D m).carrier ⊗[A] AlgebraicClosure κ)) :=
      GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
    change (1 : 𝟙_ (Over (Spec (.of (AlgebraicClosure κ)))) ⟶ _) ≫ _ = 1
    apply (L.oldResidueRecoveryPoints D m _).injective
    rw [oldResidueRecoveryPoints_square, map_one]
    exact (ComponentFieldGroup.tensorPoints (A := A) (L.geometricDilatationStage D m).carrier
      (AlgebraicClosure κ) _).map_one
  mul_hom := by
    rw [MonObj.mul_eq_mul, oldResidueRecoveryPoints_mul, Hom.mul_def]
    congr 1

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance residueRecoveryKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance residueRecoveryKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance residueRecoveryRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance residueRecoveryFieldRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance residueRecoveryFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance residueRecoveryFieldSMul : SMul E (L.residueFieldAlgebra D m E) := Algebra.toSMul
local instance residueRecoveryFieldModule : Module E (L.residueFieldAlgebra D m E) := Algebra.toModule
local instance residueRecoveryGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance residueRecoveryFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E

/-- Canonical residue/coordinate recovery on whole schemes. -/
def residueRecoveryIso : L.extendedGeometricGroup D m E ≅ L.fieldResidueObject D m E :=
  ComponentAffine.algebraIso (L.residueRecovery D m E)

/-- Same complete residue recovery preserves the retained groups for every further E. -/
theorem residueRecoveryIso_isMonHom : IsMonHom (L.residueRecoveryIso D m E).hom := by
  let hOld : IsMonHom (ComponentAffine.algebraIso
      (ComponentRecoveryGroup.oldRight (L.residueTensorEquiv D m))).hom :=
    L.oldResidueRecoveryIso_isMonHom D m
  exact @ComponentRecoveryGroup.rightExtend_isMonHom κ (AlgebraicClosure κ) E
    (L.componentResidueRing D m) (L.geometricComponentRing D m)
    _ _ _ _ _ _ _ _ _ _ _ _ _ (L.residueTensorEquiv D m) hOld

/-- Its inverse preserves groups too. No inverse-operation certificate. -/
theorem residueRecoveryIso_inv_isMonHom : IsMonHom (L.residueRecoveryIso D m E).inv := by
  letI := L.residueRecoveryIso_isMonHom D m E
  infer_instance

/-- Group equivalence on every test scheme, using the retained recovery iso. -/
def residueRecoveryPoints (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) ≃* (X ⟶ L.fieldResidueObject D m E) := by
  letI := L.residueRecoveryIso_isMonHom D m E
  exact ScalarFiber.postIsoPoints (L.residueRecoveryIso D m E) X

/-- The whole first projection is same recovery, on every test. -/
theorem residueRecoveryPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.residueRecoveryPoints D m E X p).left =
      p.left ≫ (L.residueRecoveryIso D m E).hom.left := rfl

local instance residueRecoveryTargetRing : CommRing (L.componentFieldAlgebra D m E) :=
  L.componentFieldCommRing D m E
local instance residueRecoveryTargetAlgebra : Algebra E (L.componentFieldAlgebra D m E) :=
  L.componentFieldAlgebraAlgebra D m E
local instance residueRecoveryTargetGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E

/-- Same comparison to the base-field quotient group. -/
def componentGroupMap : L.extendedGeometricGroup D m E ⟶
    AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E) :=
  (L.residueRecoveryIso D m E).hom ≫
    AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m E)

/-- Entire comparison retains the existing full coordinate map. -/
theorem componentGroupMap_coordinates :
    L.componentGroupMap D m E =
      AffineEtaleReduction.affineMap ((L.residueRecovery D m E).toAlgHom.comp
        (L.fieldComponentCoordinateMap D m E)) := by
  rw [AffineEtaleReduction.affineMap_comp]
  rfl

/-- Group law for same Pi on the source, for arbitrary E. -/
theorem componentGroupMap_isMonHom :
    IsMonHom (L.componentGroupMap D m E) := by
  letI := L.residueRecoveryIso_isMonHom D m E
  letI := L.fieldComponentMap_isMonHom D m E
  exact CategoryTheory.instIsMonHomComp _ _

/-- Every scheme test gets the quotient group homomorphism. -/
def componentPoints (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) →*
      (X ⟶ AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) := by
  letI := L.componentGroupMap_isMonHom D m E
  exact { toFun := fun p => p ≫ L.componentGroupMap D m E
          map_one' := MonObj.one_comp _
          map_mul' := fun p q => MonObj.mul_comp p q _ }

/-- The all-test quotient map retains its full Spec projection. -/
theorem componentPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.componentPoints D m E X p).left =
      p.left ≫ (L.residueRecoveryIso D m E).hom.left ≫
        (AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m E)).left := by
  change (p ≫ ((L.residueRecoveryIso D m E).hom ≫
    AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m E))).left = _
  simp only [Over.comp_left]

end LocalDensityMass.BasedLattice
