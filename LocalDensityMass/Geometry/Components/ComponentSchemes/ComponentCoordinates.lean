import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSplitCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldBaseChange
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentClassFieldEquivalence
import LocalDensityMass.Geometry.Components.RationalDescent.SplitComponentFieldCoordinates

/-! Same arbitrary-field Π coordinates are recovered as the geometric component evaluation. Source constructs the complete ring equivalences,
full comparison square and every base-field point coefficient internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentRecovery
universe u v
section
variable {k : Type u} {B S R : Type v} [CommRing k] [CommRing B]
  [CommRing S] [CommRing R] [Algebra k B] [Algebra k S] [Algebra k R]

/-- The entire algebra square, without a supplied comparison certificate. -/
def WholeSquare (f : S →ₐ[k] R) (g : B →ₐ[k] S) (h : B →ₐ[k] R) : Prop :=
  f.comp g = h

lemma wholeSquare_iff (f : S →ₐ[k] R) (g : B →ₐ[k] S) (h : B →ₐ[k] R) :
    WholeSquare f g h ↔ f.comp g = h := Iff.rfl

/-- The same algebra-to-Spec proof consumes the entire square. -/
lemma specSquareOfWhole {f : S →ₐ[k] R} {g : B →ₐ[k] S} {h : B →ₐ[k] R}
    (he : WholeSquare f g h) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom h.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : B →ₐ[k] R => Spec.map (CommRingCat.ofHom a.toRingHom)) ((wholeSquare_iff f g h).mp he)
end
end LocalDensityMass.ComponentRecovery

namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance nativeCoordinateRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeCoordinateRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance coordinateGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance nativeCoordinateRingGroup : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :=
  by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance nativeCoordinateFiniteType : Algebra.FiniteType (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRing_finiteType D m
local instance coordinateComponentGroup : _root_.Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m


local instance nativeCoordinateResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeCoordinateResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance nativeCoordinateOldFinite : Finite (L.geometricComponents D m) := L.geometricComponents_finite D m
local instance nativeCoordinateOldFintype : Fintype (L.geometricComponents D m) := Fintype.ofFinite _
local instance nativeCoordinateOldDiscrete : DiscreteTopology (L.geometricComponents D m) := L.geometricComponents_discrete D m

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativeCoordinateKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeCoordinateKappaTower : IsScalarTower κ (AlgebraicClosure κ) E :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeCoordinateExtendedRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeCoordinateExtendedGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeCoordinateFieldTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativeCoordinateFieldResidueRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeCoordinateFieldResidueRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeCoordinateSplitRight : Algebra E (L.splitComponentAlgebra D m ⊗[AlgebraicClosure κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeCoordinateNewFinite : Finite (L.extendedGeometricComponents D m E) := L.extendedGeometricComponents_finite D m E
local instance nativeCoordinateNewFintype : Fintype (L.extendedGeometricComponents D m E) := Fintype.ofFinite _
local instance nativeCoordinateNewDiscrete : DiscreteTopology (L.extendedGeometricComponents D m E) := connectedComponents_discrete _

/-- Field point on the full left geometric tensor of same source. -/
def schemeGeometricPointCoordinates (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.extendedGeometricComponentRing D m E →ₐ[E] E :=
  ComponentCoordinates.leftCoordinates p

/-- Its full prime kernel is EXACTLY the retained component projection label. -/
theorem geometricPointCoordinates_class
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    ConnectedComponents.mk (PrimeSpectrum.comap (L.schemeGeometricPointCoordinates D m E p).toRingHom ⟨⊥, inferInstance⟩) =
      L.extendedComponentClassesEquiv D m E (ComponentPointGroup.projection _ p) :=
  ComponentCoordinates.leftCoordinates_class p

/-- Every extended split coefficient is evaluated at the same class. -/
theorem geometricPointCoordinates_split
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedSplitComponentAlgebra D m E) :
    L.schemeGeometricPointCoordinates D m E p (L.extendedSplitComponentCoordinateMap D m E f) =
      f (L.extendedComponentClassesEquiv D m E (ComponentPointGroup.projection _ p)) :=
  ComponentCoordinates.split_evaluation p f

/-- Entire right target recovery, from same invariant scalar equivalence. -/
def targetRecovery : L.componentFieldAlgebra D m E ≃ₐ[E]
    L.splitComponentAlgebra D m ⊗[AlgebraicClosure κ] E :=
  ComponentRecovery.rightExtend (L.invariantScalarExtensionEquiv D m)

/-- Full right source recovery, retaining residue coefficients. -/
def residueRecovery : L.residueFieldAlgebra D m E ≃ₐ[E]
    L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E :=
  ComponentRecovery.rightExtend (L.residueTensorEquiv D m)

/-- All target coefficients survive the canonical source recovery. -/
theorem targetRecovery_tmul (b : L.invariantComponentAlgebra D m) (a : E) :
    L.targetRecovery D m E (b ⊗ₜ[κ] a) = b.val ⊗ₜ[AlgebraicClosure κ] a := by
  have h := ComponentRecovery.rightExtend_tmul (k := κ) (J := AlgebraicClosure κ)
    (E := E) (B := L.invariantComponentAlgebra D m) (C := L.splitComponentAlgebra D m)
    (L.invariantScalarExtensionEquiv D m) b a
  refine h.trans ?_
  congr 1
  ext c
  rw [invariantScalarExtensionEquiv_tmul, one_mul]

/-- All residue coefficients survive the full source recovery. -/
theorem residueRecovery_tmul (s : L.componentResidueRing D m) (a : E) :
    L.residueRecovery D m E (s ⊗ₜ[κ] a) =
      L.residueTensorEquiv D m (1 ⊗ₜ[κ] s) ⊗ₜ[AlgebraicClosure κ] a :=
  ComponentRecovery.rightExtend_tmul _ _ _

/-- Entire Π scalar comparison commutes with the recoveries. -/
theorem comparison_square (z : L.componentFieldAlgebra D m E) :
    L.residueRecovery D m E (L.fieldComponentCoordinateMap D m E z) =
      ComponentAffineField.coordinateMap E (L.splitComponentCoordinateMap D m)
        (L.targetRecovery D m E z) := by
  apply ComponentRecovery.rightExtend_square
  exact L.residueComponentBaseChangeMap_square D m

/-- The Π target becomes full functions on the point-component group. -/
def componentRecovery : L.componentFieldAlgebra D m E ≃ₐ[E]
    (L.extendedComponentGroup D m E → E) :=
  (L.targetRecovery D m E).trans
    ((Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.splitComponentAlgebra D m)).symm.trans
      ((L.splitComponentFieldRecovery D m E).trans
        (ComponentSplitField.reindex (K := E) (L.extendedComponentClassesEquiv D m E))))

/-- The full idempotent coordinate map indexed by the group classes. -/
def functionCoordinateMap : (L.extendedComponentGroup D m E → E) →ₐ[E]
    L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E :=
  (Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.geometricComponentRing D m)).toAlgHom.comp
    ((L.extendedSplitComponentCoordinateMap D m E).comp
      (ComponentSplitField.reindex (K := E) (L.extendedComponentClassesEquiv D m E)).symm.toAlgHom)

/-- Entire Π comparison is the class idempotent comparison. -/
theorem functionCoordinateMap_square (z : L.componentFieldAlgebra D m E) :
    L.functionCoordinateMap D m E (L.componentRecovery D m E z) =
      L.residueRecovery D m E (L.fieldComponentCoordinateMap D m E z) := by
  change Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.geometricComponentRing D m)
    (L.extendedSplitComponentCoordinateMap D m E
      ((ComponentSplitField.reindex (K := E) (L.extendedComponentClassesEquiv D m E)).symm
        (ComponentSplitField.reindex (K := E) (L.extendedComponentClassesEquiv D m E)
          (L.splitComponentFieldRecovery D m E
            ((Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.splitComponentAlgebra D m)).symm
              (L.targetRecovery D m E z)))))) = _
  rw [AlgEquiv.symm_apply_apply]
  rw [L.extendedSplitComponentCoordinateMap_square]
  change Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.geometricComponentRing D m)
    (ComponentSplitField.scalarMap (K := E) (L.splitComponentCoordinateMap D m)
      ((Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.splitComponentAlgebra D m)).symm
        (L.targetRecovery D m E z))) = _
  rw [ComponentCoordinates.commRight_scalarMap]
  exact (L.comparison_square D m E z).symm

/-- Whole E-algebra square retains the map and both recoveries. -/
theorem functionCoordinateMap_square_hom :
    (L.functionCoordinateMap D m E).comp (L.componentRecovery D m E).toAlgHom =
    (L.residueRecovery D m E).toAlgHom.comp (L.fieldComponentCoordinateMap D m E) := by
  apply AlgHom.ext
  exact L.functionCoordinateMap_square D m E

/-- Entire Spec square, derived from the algebra equation. -/
def functionCoordinateMapSpecSquare :=
  have he : ComponentRecovery.WholeSquare (k := E)
      (B := L.componentFieldAlgebra D m E)
      (S := L.extendedComponentGroup D m E → E)
      (R := L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E)
      (L.functionCoordinateMap D m E)
      (L.componentRecovery D m E).toAlgHom
      ((L.residueRecovery D m E).toAlgHom.comp (L.fieldComponentCoordinateMap D m E)) := by
    change (L.functionCoordinateMap D m E).comp
      (L.componentRecovery D m E).toAlgHom =
        (L.residueRecovery D m E).toAlgHom.comp (L.fieldComponentCoordinateMap D m E)
    exact L.functionCoordinateMap_square_hom D m E
  ComponentRecovery.specSquareOfWhole he

/-- The class coordinate map is injective on its whole algebra. -/
theorem functionCoordinateMap_injective : Function.Injective (L.functionCoordinateMap D m E) :=
  (Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.geometricComponentRing D m)).injective.comp
    ((L.extendedSplitComponentCoordinateMap_injective D m E).comp
      (ComponentSplitField.reindex (K := E) (L.extendedComponentClassesEquiv D m E)).symm.injective)

/-- The entire class comparison keeps its E-structure projection. -/
theorem functionCoordinateMap_spec_structure :
    Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m E).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E (L.extendedComponentGroup D m E → E))) =
    Spec.map (CommRingCat.ofHom (algebraMap E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E))) := by
  have h : (L.functionCoordinateMap D m E).toRingHom.comp
      (algebraMap E (L.extendedComponentGroup D m E → E)) =
      algebraMap E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := by
    ext a
    exact (L.functionCoordinateMap D m E).commutes a
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- Every invariant tensor coefficient has its same class value. -/
theorem componentRecovery_tmul (b : L.invariantComponentAlgebra D m) (a : E)
    (c : L.extendedComponentGroup D m E) :
    L.componentRecovery D m E (b ⊗ₜ[κ] a) c =
      a * algebraMap (AlgebraicClosure κ) E (b.val (L.geometricComponentsFieldEquiv D m E
        (L.extendedComponentClassesEquiv D m E c))) := by
  change L.splitComponentFieldRecovery D m E
    ((Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.splitComponentAlgebra D m)).symm
      (L.targetRecovery D m E (b ⊗ₜ[κ] a))) (L.extendedComponentClassesEquiv D m E c) = _
  rw [targetRecovery_tmul]
  exact L.splitComponentFieldRecovery_tmul D m E a b.val _

/-- Same Π coordinates evaluate on every point by its component class. -/
theorem comparison_point (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (z : L.componentFieldAlgebra D m E) :
    ComponentAffine.fieldPointCoordinates p
      (L.residueRecovery D m E (L.fieldComponentCoordinateMap D m E z)) =
    L.componentRecovery D m E z (ComponentPointGroup.projection _ p) := by
  rw [comparison_square, ComponentCoordinates.right_scalar_evaluation]
  change L.schemeGeometricPointCoordinates D m E p
    (L.splitComponentFieldCoordinateMap D m E
      ((Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.splitComponentAlgebra D m)).symm
        (L.targetRecovery D m E z))) = _
  rw [← L.splitComponentFieldCoordinateMap_square]
  exact L.geometricPointCoordinates_split D m E p _

/-- Entire E-algebra comparison of point postcomposition with evaluation. -/
theorem comparison_point_hom
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    (ComponentAffine.fieldPointCoordinates p).comp
      ((L.residueRecovery D m E).toAlgHom.comp (L.fieldComponentCoordinateMap D m E)) =
    (Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E)
      (ComponentPointGroup.projection _ p)).comp (L.componentRecovery D m E).toAlgHom := by
  apply AlgHom.ext
  exact L.comparison_point D m E p

/-- All point coefficients retain same class through the MulEquiv. -/
theorem comparison_point_tmul
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (b : L.invariantComponentAlgebra D m) (a : E) :
    ComponentAffine.fieldPointCoordinates p
      (L.residueRecovery D m E (L.fieldComponentCoordinateMap D m E (b ⊗ₜ[κ] a))) =
    a * algebraMap (AlgebraicClosure κ) E (b.val (L.componentClassesEquiv D m
      ((L.componentFieldClassMulEquiv D m E).symm (ComponentPointGroup.projection _ p)))) := by
  rw [comparison_point, componentRecovery_tmul]
  have h := L.componentFieldClassMulEquiv_classes D m E
    ((L.componentFieldClassMulEquiv D m E).symm (ComponentPointGroup.projection _ p))
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Whole invariant coefficients retain the same canonical reflection class. -/
theorem componentRecovery_reflection (b : L.invariantComponentAlgebra D m) (a : E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentRecovery D m E (b ⊗ₜ[κ] a)
      (L.extendedReflectionComponentElement D m E j hj) =
    a * algebraMap (AlgebraicClosure κ) E (b.val (L.canonicalSourceReflectionClass D m j hj)) := by
  rw [componentRecovery_tmul, extendedReflectionComponentElement_class]
end Reflections

end LocalDensityMass.BasedLattice
