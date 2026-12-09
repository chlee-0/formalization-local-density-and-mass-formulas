import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentTensorPointsCore
import LocalDensityMass.Geometry.Components.RationalDescent.GeometricComponentFieldEquivalence

/-! Field-extension homomorphism of point-component groups. Old closed
points and geometric class equivalence prove bijectivity and NEW rational
coverage, without closedness of the further field or transferred group laws. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentClassField
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K R : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [Algebra k R]
local instance right : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Literal right tensor prime inclusion. -/
def primeMap : PrimeSpectrum (R ⊗[k] K) → PrimeSpectrum R :=
  PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)

section Components
variable [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Right tensor component bijection, with same prime values. -/
def components : ConnectedComponents (PrimeSpectrum (R ⊗[k] K)) ≃ ConnectedComponents (PrimeSpectrum R) :=
  (ClopenComponents.homeoEquivalence
    (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.commRight k K R).symm.toRingEquiv)).trans
      (GeometricComponentField.equivalence (k := k) (K := K) (R := R))

theorem components_mk (p : PrimeSpectrum (R ⊗[k] K)) :
    components (k := k) (K := K) (ConnectedComponents.mk p) =
      ConnectedComponents.mk (primeMap (k := k) (K := K) p) := by
  change ConnectedComponents.mk (PrimeSpectrum.comap _ (PrimeSpectrum.comap _ p)) = _
  congr 1
end Components

section Groups
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance extendedGroup : GrpObj (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R K

/-- Scalar extension of rational group points, preserving products. -/
def extendPoint : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R) →*
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) := by
  let X := 𝟙_ (Over (Spec (.of K)))
  let Y := Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  let e := ComponentFieldGroup.tensorPoints (A := k) R K X
  exact {
    toFun p := e.symm (toUnit Y ≫ p)
    map_one' := by rw [MonObj.comp_one, map_one]
    map_mul' p q := by rw [MonObj.comp_mul, map_mul] }

/-- The entire extended point retains the first Spec projection. -/
theorem extendPoint_fst (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    (extendPoint (K := K) p).left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)) =
    GroupFiberNeighborhood.scalarBaseMap (A := k) K ≫ p.left := by
  let X := 𝟙_ (Over (Spec (.of K)))
  let Y := Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  have ht : ComponentFieldGroup.tensorPoints (A := k) R K X (extendPoint (K := K) p) = toUnit Y ≫ p :=
    (ComponentFieldGroup.tensorPoints (A := k) R K X).apply_symm_apply _
  have hf := ComponentFieldGroup.tensorPoints_left (A := k) R K X (extendPoint (K := K) p)
  rw [ht, Over.comp_left, Over.toUnit_left] at hf
  change (𝟙 _ ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K) ≫ p.left = _ at hf
  simpa only [Category.id_comp] using hf.symm

/-- Every extended rational point has the same component label. -/
theorem extendPoint_class [IsAlgClosed k] [Algebra.FiniteType k R]
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    components (k := k) (K := K) (ComponentPointGroup.pointClass _ (extendPoint (K := K) p)) =
      ComponentPointGroup.pointClass _ p := by
  have hm := components_mk (k := k) (K := K) (R := R)
    ((extendPoint (K := K) p).left (IsLocalRing.closedPoint K))
  refine hm.trans ?_
  change ConnectedComponents.mk
    ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)))
      ((extendPoint (K := K) p).left (IsLocalRing.closedPoint K))) = _
  have h := congrArg (fun f : Spec (.of K) ⟶ Spec (.of R) => f (IsLocalRing.closedPoint K)) (extendPoint_fst (K := K) p)
  change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)))
      ((extendPoint (K := K) p).left (IsLocalRing.closedPoint K)) =
    p.left (GroupFiberNeighborhood.scalarBaseMap (A := k) K (IsLocalRing.closedPoint K)) at h
  rw [h]
  have hc : GroupFiberNeighborhood.scalarBaseMap (A := k) K (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint k :=
    Subsingleton.elim _ _
  rw [hc]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Extension hom descends through the point congruences. -/
def groupMap : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := k) R) →*
    ComponentPointGroup.Group (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) :=
  (ComponentPointGroup.congruence (AffineEtaleReduction.affine (A := k) R)).lift
    ((ComponentPointGroup.projection (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))).comp extendPoint) (by
      intro p q h
      apply (ComponentPointGroup.projection_eq_iff _ _ _).mpr
      apply (components (k := k) (K := K) (R := R)).injective
      rw [extendPoint_class, extendPoint_class]
      exact h)

theorem groupMap_projection (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    groupMap (K := K) (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (extendPoint (K := K) p) := rfl

theorem groupMap_classes (c : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := k) R)) :
    components (k := k) (K := K) (ComponentPointGroup.classes _ (groupMap (K := K) c)) =
      ComponentPointGroup.classes _ c := by
  refine Quotient.inductionOn c ?_
  intro p
  exact extendPoint_class p

theorem groupMap_injective : Function.Injective (groupMap (k := k) (K := K) (R := R)) := by
  intro c d h
  apply ComponentPointGroup.classes_injective (AffineEtaleReduction.affine (A := k) R)
  have hc := congrArg (fun x => components (k := k) (K := K) (ComponentPointGroup.classes _ x)) h
  rw [groupMap_classes (k := k) (K := K), groupMap_classes (k := k) (K := K)] at hc
  exact hc

/-- Finite-type and closedness supply rational coverage internally. -/
theorem geometric_classes_surjective : Function.Surjective (ComponentPointGroup.classes (AffineEtaleReduction.affine (A := k) R)) := by
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) R).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact ComponentPointGroup.classes_surjective _

/-- NEW-field component group is covered by extensions of old points. -/
theorem groupMap_surjective : Function.Surjective (groupMap (k := k) (K := K) (R := R)) := by
  intro c
  obtain ⟨d, hd⟩ := geometric_classes_surjective (k := k) (R := R) (components (k := k) (K := K) (ComponentPointGroup.classes _ c))
  refine ⟨d, ?_⟩
  apply ComponentPointGroup.classes_injective (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))
  apply (components (k := k) (K := K) (R := R)).injective
  rw [groupMap_classes]
  exact hd

/-- True group equivalence between component groups, not a set transfer. -/
def groupEquiv : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := k) R) ≃*
    ComponentPointGroup.Group (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) where
  toEquiv := Equiv.ofBijective groupMap ⟨groupMap_injective, groupMap_surjective⟩
  map_mul' := groupMap.map_mul

/-- NEW arbitrary field has rational points on every component. -/
theorem extended_classes_surjective : Function.Surjective
    (ComponentPointGroup.classes (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) := by
  intro c
  obtain ⟨d, hd⟩ := geometric_classes_surjective (k := k) (R := R) (components (k := k) (K := K) c)
  refine ⟨groupMap (K := K) d, ?_⟩
  apply (components (k := k) (K := K) (R := R)).injective
  rw [groupMap_classes]
  exact hd
end Groups
end LocalDensityMass.ComponentClassField
