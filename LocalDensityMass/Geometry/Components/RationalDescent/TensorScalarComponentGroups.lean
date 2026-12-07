import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ComparisonTowerCoordinates

/-! Semilinear tensor point automorphisms descend through their point-component congruences. Full scheme maps and field projections are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.TensorScalarComponent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def fieldIso (τ : E ≃ₐ[k] E) : Spec (.of E) ≅ Spec (.of E) :=
  Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op

theorem fieldIso_base (τ : E ≃ₐ[k] E) :
    (fieldIso τ).hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) E =
      GroupFiberNeighborhood.scalarBaseMap (A := k) E := by
  change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact τ.commutes a

variable (R : Type u) [CommRing R] [Algebra k R]
local instance scalarRight : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra

def ringEquiv (τ : E ≃ₐ[k] E) : R ⊗[k] E ≃+* R ⊗[k] E :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) τ).toRingEquiv

theorem ringEquiv_tmul (τ : E ≃ₐ[k] E) (r : R) (a : E) :
    ringEquiv R τ (r ⊗ₜ[k] a) = r ⊗ₜ[k] τ a := rfl

def schemeIso (τ : E ≃ₐ[k] E) : Spec (.of (R ⊗[k] E)) ≅ Spec (.of (R ⊗[k] E)) :=
  Scheme.Spec.mapIso (ringEquiv R τ).toCommRingCatIso.op

/-- Whole typed projection equations assemble the same scalar pullback square. -/
theorem pullback_square {X Y Z P : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (e : pullback f g ≅ P) (s : P ⟶ P) (t : pullback f g ⟶ pullback f g)
    (v : Y ⟶ Y) (i : P ⟶ X) (j : P ⟶ Y)
    (hi : e.inv ≫ pullback.fst f g = i) (hj : e.inv ≫ pullback.snd f g = j)
    (hti : t ≫ pullback.fst f g = pullback.fst f g)
    (htj : t ≫ pullback.snd f g = pullback.snd f g ≫ v)
    (hsi : s ≫ i = i) (hsj : s ≫ j = j ≫ v) :
    s ≫ e.inv = e.inv ≫ t := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [hti, hi, hsi]
  · simp only [Category.assoc]
    rw [htj, ← Category.assoc e.inv, hj, hsj]

/-- Both entire pullback projections identify the tensor scalar map. -/
theorem schemeIso_pullback (τ : E ≃ₐ[k] E) :
    (schemeIso R τ).hom ≫ (pullbackSpecIso k R E).inv =
    (pullbackSpecIso k R E).inv ≫ ScalarFiber.map
      (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
      (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ) := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) E
  let X := AffineEtaleReduction.affine (A := k) R
  let e : pullback X.hom b ≅ Spec (.of (R ⊗[k] E)) := pullbackSpecIso k R E
  let i : Spec (.of (R ⊗[k] E)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let j : Spec (.of (R ⊗[k] E)) ⟶ Spec (.of E) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : E →ₐ[k] R ⊗[k] E).toRingHom)
  have hi : e.inv ≫ pullback.fst X.hom b = i := pullbackSpecIso_inv_fst k R E
  have hj : e.inv ≫ pullback.snd X.hom b = j := pullbackSpecIso_inv_snd k R E
  have hsi : (schemeIso R τ).hom ≫ i = i := by
    change Spec.map (CommRingCat.ofHom (ringEquiv R τ).toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    change r ⊗ₜ[k] τ 1 = r ⊗ₜ[k] (1 : E)
    rw [map_one]
  have hsj : (schemeIso R τ).hom ≫ j = j ≫ (fieldIso τ).hom := by
    change Spec.map (CommRingCat.ofHom (ringEquiv R τ).toRingHom) ≫ Spec.map _ =
      Spec.map _ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  exact pullback_square X.hom b e (schemeIso R τ).hom
    (ScalarFiber.map b X (fieldIso τ) (fieldIso_base τ)) (fieldIso τ).hom i j hi hj
    (ScalarFiber.map_fst b X (fieldIso τ) (fieldIso_base τ))
    (ScalarFiber.map_snd b X (fieldIso τ) (fieldIso_base τ)) hsi hsj

theorem ringEquiv_refl : ringEquiv R (AlgEquiv.refl : E ≃ₐ[k] E) = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => rfl

theorem ringEquiv_trans (σ τ : E ≃ₐ[k] E) :
    ringEquiv R (σ.trans τ) = (ringEquiv R σ).trans (ringEquiv R τ) := by
  apply RingEquiv.ext
  intro z
  change ringEquiv R (σ.trans τ) z = ringEquiv R τ (ringEquiv R σ z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => rfl

variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance scalarTensorGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E

/-- Point MulEquiv from the same scalar pullback group. -/
def points (τ : E ≃ₐ[k] E) :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) ≃*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) := by
  letI := GroupFiberNeighborhood.fiberGroup (A := k) R E
  let e := GroupFiberNeighborhood.tensorOverIso (A := k) R E
  let hh : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.hom := hh
  let hi : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  letI : IsMonHom e.symm.hom := hi
  exact (@ScalarFiber.postIsoPoints _ _ _ _ _ e.symm hi _).trans
    ((ScalarFiber.pointsScalarEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
      (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ)).trans
        (@ScalarFiber.postIsoPoints _ _ _ _ _ e hh _))

/-- Postcomposing the whole square cancels the inverse isomorphism. -/
theorem point_square {P Q T : Scheme.{u}} (e : Q ≅ P) (s : P ⟶ P) (t : Q ⟶ Q)
    (h : s ≫ e.inv = e.inv ≫ t) (v : T ⟶ T) (p : T ⟶ P) :
    (v ≫ (p ≫ e.inv) ≫ t) ≫ e.hom = v ≫ p ≫ s := by
  have hs : (e.inv ≫ t) ≫ e.hom = s := by
    rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    (v ≫ (p ≫ e.inv) ≫ t) ≫ e.hom = v ≫ p ≫ ((e.inv ≫ t) ≫ e.hom) := by
      simp only [Category.assoc]
    _ = v ≫ p ≫ s := congrArg (fun q => v ≫ p ≫ q) hs

/-- Entire semilinear point, with base field/maps. -/
theorem points_left (τ : E ≃ₐ[k] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E))) :
    (points R τ p).left = (fieldIso τ).inv ≫ p.left ≫ (schemeIso R τ).hom := by
  change (ScalarFiber.pointsScalarEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
    (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ)
      (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := k) R E).inv)).left ≫
        (pullbackSpecIso k R E).hom = _
  rw [ScalarFiber.pointsScalarEquiv_left]
  exact point_square (pullbackSpecIso k R E) (schemeIso R τ).hom
    (ScalarFiber.map (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
      (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ))
    (schemeIso_pullback R τ) (fieldIso τ).inv p.left

end LocalDensityMass.TensorScalarComponent

namespace LocalDensityMass.PointSemilinear
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type u} [Field E] (G : Over (Spec (.of E))) [GrpObj G]
variable (f : Spec (.of E) ≅ Spec (.of E)) (e : G.left ≅ G.left)
  (a : ComponentPointGroup.Points G ≃* ComponentPointGroup.Points G)
  (ha : ∀ p, (a p).left = f.inv ≫ p.left ≫ e.hom)
include f e a ha

/-- Full semilinear point equality supplies the geometric class law. -/
theorem pointClass (p : ComponentPointGroup.Points G) :
    ComponentPointGroup.pointClass G (a p) =
      schemeComponentEquiv e (ComponentPointGroup.pointClass G p) := by
  have hx := congrArg (fun g : Spec (.of E) ⟶ G.left => g (IsLocalRing.closedPoint E)) (ha p)
  change (a p).left (IsLocalRing.closedPoint E) = e.hom (p.left (f.inv (IsLocalRing.closedPoint E))) at hx
  have hz : f.inv (IsLocalRing.closedPoint E) = IsLocalRing.closedPoint E := Subsingleton.elim _ _
  rw [hz] at hx
  exact congrArg ConnectedComponents.mk hx

/-- The congruence receives a multiplicative point map. -/
def groupMap : ComponentPointGroup.Group G →* ComponentPointGroup.Group G :=
  (ComponentPointGroup.congruence G).lift
    ((ComponentPointGroup.projection G).comp a.toMonoidHom) (by
      intro p q h
      apply (ComponentPointGroup.projection_eq_iff G _ _).mpr
      change ComponentPointGroup.pointClass G (a p) = ComponentPointGroup.pointClass G (a q)
      rw [pointClass G f e a ha, pointClass G f e a ha]
      exact congrArg (schemeComponentEquiv e) h)

theorem groupMap_projection (p : ComponentPointGroup.Points G) :
    groupMap G f e a ha (ComponentPointGroup.projection G p) = ComponentPointGroup.projection G (a p) := rfl

theorem groupMap_classes (c : ComponentPointGroup.Group G) :
    ComponentPointGroup.classes G (groupMap G f e a ha c) =
      schemeComponentEquiv e (ComponentPointGroup.classes G c) := by
  refine Quotient.inductionOn c ?_
  intro p
  exact pointClass G f e a ha p

theorem groupMap_injective : Function.Injective (groupMap G f e a ha) := by
  intro c d h
  apply ComponentPointGroup.classes_injective G
  apply (schemeComponentEquiv e).injective
  rw [← groupMap_classes G f e a ha, ← groupMap_classes G f e a ha, h]

theorem groupMap_surjective : Function.Surjective (groupMap G f e a ha) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  refine ⟨ComponentPointGroup.projection G (a.symm p), ?_⟩
  rw [groupMap_projection, MulEquiv.apply_symm_apply]
  rfl

/-- Group MulEquiv from congruence descent, not a set transfer. -/
def groupEquiv : ComponentPointGroup.Group G ≃* ComponentPointGroup.Group G where
  toEquiv := Equiv.ofBijective (groupMap G f e a ha)
    ⟨groupMap_injective G f e a ha, groupMap_surjective G f e a ha⟩
  map_mul' := (groupMap G f e a ha).map_mul

end LocalDensityMass.PointSemilinear
