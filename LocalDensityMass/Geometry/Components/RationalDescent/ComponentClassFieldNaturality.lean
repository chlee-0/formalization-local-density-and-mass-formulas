import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldEquivalence
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerGroup

/-! Identity and tower naturality of point-component groups. scalar points and canonical tensor group isomorphisms identify every class;
the intermediate and further fields need not be algebraically closed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentClassField
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K E R : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [CommRing R] [Algebra k R] [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance naturalRightK : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance naturalRightE : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance naturalIteratedRight : Algebra E ((R ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance naturalMiddleGroup : GrpObj (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R K
local instance naturalDirectGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E
local instance naturalIteratedGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((R ⊗[k] K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (R ⊗[k] K) E
local instance naturalTowerHom : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).hom :=
  ComponentFieldGroup.towerIso_isMonHom
local instance naturalTowerInv : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).inv :=
  inferInstance

/-- Two-step scalar points equal direct points through the canonical iso. -/
theorem extendPoint_tower (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    extendPoint (k := K) (K := E) (extendPoint (k := k) (K := K) p) =
      extendPoint (k := k) (K := E) p ≫
        (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).hom := by
  apply (ComponentFieldGroup.iteratedPoints (k := k) (K := K) (𝟙_ (Over (Spec (.of E))))).injective
  rw [ComponentFieldGroup.towerPoints_square]
  apply Over.OverMorphism.ext
  rw [ComponentFieldGroup.iteratedPoints_left, ComponentFieldGroup.tensorPoints_left, extendPoint_fst]
  rw [← Category.assoc, extendPoint_fst, Category.assoc, extendPoint_fst,
    ← Category.assoc, ComponentFieldGroup.scalarBaseMap_tower]

/-- Extension of every intermediate-field point, using retained groups. -/
def towerPointMap : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) →*
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  (ComponentPointGroup.pointsMap (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).inv).comp
    (extendPoint (k := K) (K := E))

theorem towerPointMap_extendPoint (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    towerPointMap (K := K) (E := E) (extendPoint (K := K) p) = extendPoint (K := E) p := by
  change extendPoint (k := K) (K := E) (extendPoint (K := K) p) ≫ _ = _
  rw [extendPoint_tower, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [GrpObj (AffineEtaleReduction.affine (A := k) R)] in
/-- Full Spec projection of the inverse tower isomorphism. -/
theorem towerIso_inv_projection :
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).inv.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] E)) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R ⊗[k] K →+* (R ⊗[k] K) ⊗[K] E)) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)) := by
  rw [← ComponentFieldGroup.towerIso_hom_comp_projection (k := k) (K := K) (E := E) (B := R)]
  simp only [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]

/-- Every intermediate point retains its closed-base class after extension. -/
theorem towerPointMap_class [IsAlgClosed k] [Algebra.FiniteType k R]
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :
    components (k := k) (K := E) (ComponentPointGroup.pointClass _ (towerPointMap (E := E) p)) =
      components (k := k) (K := K) (ComponentPointGroup.pointClass _ p) := by
  have he := components_mk (k := k) (K := E) (R := R)
    ((towerPointMap (E := E) p).left (IsLocalRing.closedPoint E))
  have hk := components_mk (k := k) (K := K) (R := R)
    (p.left (IsLocalRing.closedPoint K))
  refine he.trans (Eq.trans ?_ hk.symm)
  have h : (towerPointMap (E := E) p).left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] E)) =
      GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ p.left ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)) := by
    change ((extendPoint (k := K) (K := E) p).left ≫
      (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := R)).inv.left) ≫ _ = _
    rw [Category.assoc, towerIso_inv_projection, ← Category.assoc, extendPoint_fst, Category.assoc]
  have hv := congrArg (fun f : Spec (.of E) ⟶ Spec (.of R) => f (IsLocalRing.closedPoint E)) h
  change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] E)))
      ((towerPointMap (E := E) p).left (IsLocalRing.closedPoint E)) =
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] K)))
      (p.left (GroupFiberNeighborhood.scalarBaseMap (A := K) E (IsLocalRing.closedPoint E))) at hv
  have hc : GroupFiberNeighborhood.scalarBaseMap (A := K) E (IsLocalRing.closedPoint E) = IsLocalRing.closedPoint K :=
    Subsingleton.elim _ _
  rw [hc] at hv
  exact congrArg ConnectedComponents.mk hv

variable [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Group equivalence, identified below with every scalar point. -/
def towerClassEquiv : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) ≃*
    ComponentPointGroup.Group (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  (groupEquiv (k := k) (K := K) (R := R)).symm.trans (groupEquiv (k := k) (K := E) (R := R))

/-- The tower equivalence is scalar extension on all intermediate rational points. -/
theorem towerClassEquiv_projection
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :
    towerClassEquiv (E := E) (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (towerPointMap (E := E) p) := by
  apply ComponentPointGroup.classes_injective _
  apply (components (k := k) (K := E) (R := R)).injective
  change components (k := k) (K := E) (ComponentPointGroup.classes _
    (groupMap (K := E) ((groupEquiv (K := K) (R := R)).symm (ComponentPointGroup.projection _ p)))) = _
  rw [groupMap_classes]
  change ComponentPointGroup.classes _ ((groupEquiv (K := K) (R := R)).symm (ComponentPointGroup.projection _ p)) =
    components (k := k) (K := E) (ComponentPointGroup.pointClass _ (towerPointMap (E := E) p))
  rw [towerPointMap_class]
  have h := groupMap_classes (k := k) (K := K)
    ((groupEquiv (K := K) (R := R)).symm (ComponentPointGroup.projection _ p))
  change components (k := k) (K := K) (ComponentPointGroup.classes _
    (groupEquiv (K := K) (R := R) ((groupEquiv (K := K) (R := R)).symm (ComponentPointGroup.projection _ p)))) = _ at h
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

omit [Algebra K E] [IsScalarTower k K E] in
/-- Class extension commutes with the tower. -/
theorem towerClassEquiv_apply_groupEquiv (c : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := k) R)) :
    towerClassEquiv (K := K) (E := E) (groupEquiv (K := K) c) = groupEquiv (K := E) c :=
  congrArg (groupEquiv (K := E) (R := R)) ((groupEquiv (K := K) (R := R)).symm_apply_apply c)

omit [Algebra K E] [IsScalarTower k K E] in
/-- All classes retain the same geometric component label. -/
theorem towerClassEquiv_classes (c : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :
    components (k := k) (K := E) (ComponentPointGroup.classes _ (towerClassEquiv (E := E) c)) =
      components (k := k) (K := K) (ComponentPointGroup.classes _ c) := by
  obtain ⟨d, rfl⟩ := (groupEquiv (K := K) (R := R)).surjective c
  rw [towerClassEquiv_apply_groupEquiv]
  exact (groupMap_classes (K := E) d).trans (groupMap_classes (K := K) d).symm

/-- Transition through the same field group is the identity. -/
theorem towerClassEquiv_refl : towerClassEquiv (k := k) (K := K) (E := K) (R := R) = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro c
  exact (groupEquiv (K := K) (R := R)).apply_symm_apply c

section Composition
variable {T : Type u} [Field T] [Algebra k T]
local instance naturalRightT : Algebra T (R ⊗[k] T) := Algebra.TensorProduct.rightAlgebra
local instance naturalGroupT : GrpObj (AffineEtaleReduction.affine (A := T) (R ⊗[k] T)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R T

omit [Algebra K E] [IsScalarTower k K E] in
/-- Whole group transition is coherent for three further fields. -/
theorem towerClassEquiv_comp (c : ComponentPointGroup.Group (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :
    towerClassEquiv (K := E) (E := T) (towerClassEquiv (K := K) (E := E) c) =
      towerClassEquiv (K := K) (E := T) c := by
  change groupEquiv (K := T) ((groupEquiv (K := E) (R := R)).symm
    (groupEquiv (K := E) ((groupEquiv (K := K) (R := R)).symm c))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl
end Composition

section Identity
local instance naturalIdentityRight : Algebra k (R ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
local instance naturalIdentityGroup : GrpObj (AffineEtaleReduction.affine (A := k) (R ⊗[k] k)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R k
local instance naturalIdentityHom : IsMonHom (ComponentFieldTower.identityIso (k := k) (B := R)).hom :=
  ComponentFieldGroup.identityIso_isMonHom
local instance naturalIdentityInv : IsMonHom (ComponentFieldTower.identityIso (k := k) (B := R)).inv := inferInstance

omit [IsAlgClosed k] [Algebra.FiniteType k R] in
/-- Identity scalar extension is the canonical group isomorphism on points. -/
theorem extendPoint_identity (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) :
    extendPoint (K := k) p = p ≫ (ComponentFieldTower.identityIso (k := k) (B := R)).hom := by
  apply (ComponentFieldGroup.identityPoints (𝟙_ (Over (Spec (.of k))))).injective
  rw [ComponentFieldGroup.identityPoints_square]
  apply Over.OverMorphism.ext
  rw [ComponentFieldGroup.identityPoints_left, extendPoint_fst,
    ComponentFieldGroup.scalarBaseMap_identity, Category.id_comp]

/-- Identity class equivalence agrees with the canonical retained group iso. -/
theorem groupEquiv_identity :
    groupEquiv (k := k) (K := k) (R := R) =
      ComponentPointGroup.isoEquiv (ComponentFieldTower.identityIso (k := k) (B := R)) := by
  apply MulEquiv.ext
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  change ComponentPointGroup.projection _ (extendPoint (K := k) p) =
    ComponentPointGroup.projection _ (p ≫ (ComponentFieldTower.identityIso (k := k) (B := R)).hom)
  rw [extendPoint_identity]
end Identity
end LocalDensityMass.ComponentClassField
