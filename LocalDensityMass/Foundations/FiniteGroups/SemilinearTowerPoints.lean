import LocalDensityMass.Foundations.FlatDescent.SemilinearTensorTowers
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldNaturality

/-! Whole scalar point naturality from the tensor pullback projections.
The same point groups and canonical tower are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SemilinearTowerPoint
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K E B : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [CommRing B] [Algebra k B] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance middleRight : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance directRight : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance iteratedRight : Algebra E ((B ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance middleGroup : GrpObj (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B K
local instance directGroup : GrpObj (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B E
local instance iteratedGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((B ⊗[k] K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (B ⊗[k] K) E
local instance towerHom : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom :=
  ComponentFieldGroup.towerIso_isMonHom
local instance towerInv : IsMonHom (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).inv :=
  inferInstance

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- The complete intermediate projection is the same scalar inclusion. -/
theorem inclusion_spec :
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) :
        B ⊗[k] K →+* (B ⊗[k] K) ⊗[K] E)) =
    Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) := by
  change Spec.map (CommRingCat.ofHom
      (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := E) (B := B)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) :
          B ⊗[k] K →+* (B ⊗[k] K) ⊗[K] E)) = _
  rw [← Spec.map_comp]
  rfl

/-- ALL scheme-test points are detected by the full intermediate projection. -/
def intermediatePoints (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) ≃*
      (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E) ⟶
        AffineEtaleReduction.affine (A := K) (B ⊗[k] K)) :=
  (ScalarFiber.postIsoPoints (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)) X).trans
    (ComponentFieldGroup.tensorPoints (A := K) (B ⊗[k] K) E X)

theorem intermediatePoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :
    (intermediatePoints (k := k) (K := K) (B := B) X p).left = p.left ≫
      Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) := by
  change (ComponentFieldGroup.tensorPoints (A := K) (B ⊗[k] K) E X
    (p ≫ (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom)).left = _
  rw [ComponentFieldGroup.tensorPoints_left, Over.comp_left, Category.assoc, inclusion_spec]

/-- Entire points, not just their component labels, are reflected faithfully. -/
theorem point_ext (X : Over (Spec (.of E)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := E) (B ⊗[k] E))
    (h : p.left ≫ Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) =
      q.left ≫ Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B)))) : p = q := by
  apply (intermediatePoints (k := k) (K := K) (B := B) X).injective
  apply Over.OverMorphism.ext
  rw [intermediatePoints_left, intermediatePoints_left]
  exact h

/-- Every intermediate-field point retains the full tensor projection. -/
theorem towerPointMap_projection
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K))) :
    (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p).left ≫
      Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) =
    GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ p.left := by
  rw [← inclusion_spec]
  change ((ComponentClassField.extendPoint (k := K) (K := E) p).left ≫
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).inv.left) ≫
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom.left ≫ _ = _
  rw [← Category.assoc]
  change ((ComponentClassField.extendPoint (k := K) (K := E) p ≫
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).inv) ≫
    (ComponentFieldTower.towerIso (k := k) (K := K) (E := E) (B := B)).hom).left ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ComponentClassField.extendPoint_fst p

/-- Full field-point scalar coordinates follow from the projection equality. -/
theorem towerPointMap_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)))
    (z : B ⊗[k] K) :
    ComponentAffine.fieldPointCoordinates (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p)
      (SemilinearTower.inclusion (k := k) (K := K) (E := E) z) =
    algebraMap K E (ComponentAffine.fieldPointCoordinates p z) := by
  have hv : CommRingCat.ofHom
      ((ComponentAffine.fieldPointCoordinates (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p)).toRingHom.comp
        (SemilinearTower.inclusion (k := k) (K := K) (E := E))) =
    CommRingCat.ofHom ((algebraMap K E).comp (ComponentAffine.fieldPointCoordinates p).toRingHom) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B)) ≫
      CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p)).toRingHom) =
      Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom ≫ CommRingCat.ofHom (algebraMap K E))
    rw [Spec.map_comp, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec,
      ComponentAffine.fieldPointCoordinates_spec]
    exact towerPointMap_projection p
  exact congrArg (fun f : CommRingCat.of (B ⊗[k] K) ⟶ CommRingCat.of E => f z) hv

section Semilinear
variable {a : Type u} [Field a] [Algebra a K] [Algebra a E]

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] [IsScalarTower k K E] in
/-- The inverse field Spec maps commute by the ordinary scalar equation. -/
theorem inverse_field_square (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x)) :
    (TensorScalarComponent.fieldIso τ).inv ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E =
    GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ (TensorScalarComponent.fieldIso σ).inv := by
  change Spec.map (CommRingCat.ofHom τ.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
    Spec.map (CommRingCat.ofHom (algebraMap K E)) ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact SemilinearTower.inverse_compatible σ τ h x

/-- Full point-composite equality follows from genuine point maps and the entire Spec square. -/
theorem points_natural (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x))
    (eK : Spec (.of (B ⊗[k] K)) ≅ Spec (.of (B ⊗[k] K)))
    (eE : Spec (.of (B ⊗[k] E)) ≅ Spec (.of (B ⊗[k] E)))
    (tK : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)) ≃*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)))
    (tE : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) ≃*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)))
    (hK : ∀ p, (tK p).left = (TensorScalarComponent.fieldIso σ).inv ≫ p.left ≫ eK.hom)
    (hE : ∀ p, (tE p).left = (TensorScalarComponent.fieldIso τ).inv ≫ p.left ≫ eE.hom)
    (hs : eE.hom ≫ Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) =
      Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B))) ≫ eK.hom)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K))) :
    tE (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p) =
      ComponentClassField.towerPointMap (k := k) (K := K) (E := E) (tK p) := by
  apply point_ext (k := k) (K := K) (B := B) (𝟙_ (Over (Spec (.of E))))
  let i := Spec.map (CommRingCat.ofHom (SemilinearTower.inclusion (k := k) (K := K) (E := E) (B := B)))
  let q := ComponentClassField.towerPointMap (k := k) (K := K) (E := E) p
  change (tE q).left ≫ i = (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) (tK p)).left ≫ i
  calc
    (tE q).left ≫ i = (TensorScalarComponent.fieldIso τ).inv ≫ q.left ≫ eE.hom ≫ i := by
      rw [hE]; simp only [Category.assoc]
    _ = (TensorScalarComponent.fieldIso τ).inv ≫ q.left ≫ i ≫ eK.hom := by rw [hs]
    _ = ((TensorScalarComponent.fieldIso τ).inv ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E) ≫
        p.left ≫ eK.hom := by
      rw [← Category.assoc q.left i eK.hom, towerPointMap_projection]
      simp only [Category.assoc]
    _ = GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ (tK p).left := by
      rw [inverse_field_square σ τ h, hK]
      simp only [Category.assoc]
    _ = (ComponentClassField.towerPointMap (k := k) (K := K) (E := E) (tK p)).left ≫ i :=
      (towerPointMap_projection (k := k) (K := K) (E := E) (tK p)).symm

end Semilinear
end LocalDensityMass.SemilinearTowerPoint
