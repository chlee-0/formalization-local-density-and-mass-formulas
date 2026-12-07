import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitMap

/-! The right chart action on global sections and its affine orbit map. -/

noncomputable section

universe u

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineChartRightCoaction

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

section Coordinates

variable {k H : Type u} [Field k] [CommRing H] [Algebra k H]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]

local notation "GroupScheme" => affine (A := k) H
local notation "ChartRing" => NaiveOrthogonal.globalRing E

variable (a : E ⊗ (affine (A := k) H) ⟶ E)

/-- Coordinates of the right action evaluated at the universal affine pair. -/
def coactionAlgHom : ChartRing →ₐ[k] ChartRing ⊗[k] H := by
  let x : affine (A := k) (ChartRing ⊗[k] H) ⟶ E :=
    affineMap (Algebra.TensorProduct.includeLeft : ChartRing →ₐ[k] ChartRing ⊗[k] H) ≫
      (ComponentAffine.globalIso E).inv
  let g : affine (A := k) (ChartRing ⊗[k] H) ⟶ GroupScheme :=
    affineMap (Algebra.TensorProduct.includeRight : H →ₐ[k] ChartRing ⊗[k] H)
  exact coordinates ChartRing (CartesianMonoidalCategory.lift x g ≫ a ≫
    (ComponentAffine.globalIso E).hom)

/-- Specialization of the universal coordinate map at an arbitrary scalar pair. -/
theorem coactionAlgHom_evaluate {T : Type u} [CommRing T] [Algebra k T]
    (f : ChartRing →ₐ[k] T) (g : H →ₐ[k] T) :
    (Algebra.TensorProduct.productMap f g).comp (coactionAlgHom E a) =
      coordinates ChartRing (lift (affineMap f ≫ (ComponentAffine.globalIso E).inv) (affineMap g) ≫
        a ≫ (ComponentAffine.globalIso E).hom) := by
  let p := Algebra.TensorProduct.productMap f g
  have hf : p.comp Algebra.TensorProduct.includeLeft = f := by
    ext x
    simp [p]
  have hg : p.comp Algebra.TensorProduct.includeRight = g := by
    ext x
    simp [p]
  rw [coactionAlgHom, ← coordinates_comp]
  congr 1
  simp only [← Category.assoc, comp_lift, ← affineMap_comp]
  rw [show (Algebra.TensorProduct.productMap f g) = p from rfl, hf, hg]

variable [GrpObj (affine (A := k) H)]

variable
  (hone : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E),
    lift x (1 : W ⟶ affine (A := k) H) ≫ a = x)
  (hmul : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E) (s t : W ⟶ affine (A := k) H),
    lift x (s * t) ≫ a = lift (lift x s ≫ a) t ≫ a)

include hone in
private theorem eval_counit :
    (Algebra.TensorProduct.productMap (AlgHom.id k ChartRing)
        ((Algebra.ofId k ChartRing).comp (counit (A := k) H))).comp (coactionAlgHom E a) =
      AlgHom.id k ChartRing := by
  have he := affineMap_coordinates H (1 : affine (A := k) ChartRing ⟶ GroupScheme)
  rw [coordinates_one] at he
  rw [coactionAlgHom_evaluate, he, ← Category.assoc, hone,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, coordinates_affineMap]

include hmul in
private theorem eval_coassoc :
    (Algebra.TensorProduct.assoc k k k ChartRing H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (coactionAlgHom E a) (AlgHom.id k H)).comp
          (coactionAlgHom E a)) =
      (Algebra.TensorProduct.map (AlgHom.id k ChartRing) (comultiplication (A := k) H)).comp
        (coactionAlgHom E a) := by
  let T := ChartRing ⊗[k] (H ⊗[k] H)
  let f : ChartRing →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let g : H →ₐ[k] T := Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let h : H →ₐ[k] T := Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  let j : ChartRing ⊗[k] H →ₐ[k] T :=
    (Algebra.TensorProduct.assoc k k k ChartRing H H).toAlgHom.comp Algebra.TensorProduct.includeLeft
  let p := j.comp (coactionAlgHom E a)
  let q := (Algebra.TensorProduct.productMap g h).comp (comultiplication (A := k) H)
  have hfg : Algebra.TensorProduct.productMap f g = j := by
    ext x
    · simp [f, j]
      rfl
    · simp [g, j]
  have hgh : Algebra.TensorProduct.productMap g h =
      (Algebra.TensorProduct.includeRight : H ⊗[k] H →ₐ[k] T) := by
    ext x <;> (simp [g, h, ← Algebra.TensorProduct.one_def]; rfl)
  have hp : affineMap p ≫ (ComponentAffine.globalIso E).inv =
      lift (affineMap f ≫ (ComponentAffine.globalIso E).inv) (affineMap g) ≫ a := by
    have he := coactionAlgHom_evaluate E a f g
    rw [hfg] at he
    change p = _ at he
    rw [he, affineMap_coordinates]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hq : affineMap q = affineMap g * affineMap h := by
    have he := coordinates_mul H (affineMap g) (affineMap h)
    simp only [coordinates_affineMap] at he
    change _ = q at he
    rw [← he, affineMap_coordinates]
  have hpmap :
      (Algebra.TensorProduct.assoc k k k ChartRing H H).toAlgHom.comp
          (Algebra.TensorProduct.map (coactionAlgHom E a) (AlgHom.id k H)) =
        Algebra.TensorProduct.productMap p h := by
    ext x
    · simp [p, j]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
        AlgHom.id_apply, Algebra.TensorProduct.productMap_apply_tmul, one_mul]
      change (Algebra.TensorProduct.assoc k k k ChartRing H H)
          (((1 : ChartRing) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] x) = h x
      rw [Algebra.TensorProduct.assoc_tmul]
      rfl
  have hqmap : Algebra.TensorProduct.map (AlgHom.id k ChartRing) (comultiplication (A := k) H) =
      Algebra.TensorProduct.productMap f q := by
    rw [show q = (Algebra.TensorProduct.includeRight : H ⊗[k] H →ₐ[k] T).comp
        (comultiplication (A := k) H) from congrArg
          (fun j => j.comp (comultiplication (A := k) H)) hgh]
    ext x <;> simp [f]
  rw [← AlgHom.comp_assoc, hpmap, hqmap, coactionAlgHom_evaluate, coactionAlgHom_evaluate, hp, hq,
    ← Category.assoc, ← Category.assoc, hmul]

end Coordinates

private theorem coassoc_toLinearMap {k A H : Type u}
    [Field k] [CommRing A] [CommRing H] [Algebra k A] [Algebra k H]
    (δ : A →ₐ[k] A ⊗[k] H) (Δ : H →ₐ[k] H ⊗[k] H)
    (h : (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
          ((Algebra.TensorProduct.map δ (AlgHom.id k H)).comp δ) =
        (Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp δ) :
    TensorProduct.assoc k A H H ∘ₗ δ.toLinearMap.rTensor H ∘ₗ δ.toLinearMap =
      Δ.toLinearMap.lTensor A ∘ₗ δ.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hx : (TensorProduct.assoc k A H H)
      ((Algebra.TensorProduct.map δ (AlgHom.id k H)).toLinearMap (δ x)) =
        (Algebra.TensorProduct.map (AlgHom.id k A) Δ).toLinearMap (δ x) :=
    AlgHom.congr_fun h x
  simpa only [Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_id, LinearMap.comp_apply,
    LinearMap.rTensor_def, LinearMap.lTensor_def, LinearEquiv.coe_coe,
    AlgHom.toLinearMap_apply] using hx

private theorem counit_toLinearMap {k A H : Type u}
    [Field k] [CommRing A] [CommRing H] [Algebra k A] [Algebra k H]
    (δ : A →ₐ[k] A ⊗[k] H) (ε : H →ₐ[k] k)
    (h : (Algebra.TensorProduct.productMap (AlgHom.id k A)
        ((Algebra.ofId k A).comp ε)).comp δ = AlgHom.id k A) :
    ε.toLinearMap.lTensor A ∘ₗ δ.toLinearMap = (TensorProduct.mk k A k).flip 1 := by
  apply LinearMap.ext
  intro x
  apply (TensorProduct.rid k A).injective
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    TensorProduct.rid_tmul, one_smul, AlgHom.toLinearMap_apply]
  have hx := AlgHom.congr_fun h x
  change (Algebra.TensorProduct.productMap (AlgHom.id k A)
        ((Algebra.ofId k A).comp ε)) (δ x) = x at hx
  calc
    _ = Algebra.TensorProduct.productMap (AlgHom.id k A)
        ((Algebra.ofId k A).comp ε) (δ x) := by
      generalize δ x = t
      induction t using TensorProduct.inductionOn with
      | add t s ht hs => simp only [map_add, ht, hs]
      | tmul a b => simp [LinearMap.lTensor_def, Algebra.smul_def, mul_comm]
    _ = x := hx

section Hopf

open TauCeti
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]
  (a : E ⊗ affine (A := k) H ⟶ E)
  (hone : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E),
    lift x (1 : W ⟶ affine (A := k) H) ≫ a = x)
  (hmul : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E)
    (s t : W ⟶ affine (A := k) H), lift x (s * t) ≫ a = lift (lift x s ≫ a) t ≫ a)

local notation "ChartRing" => NaiveOrthogonal.globalRing E

/-- The comodule algebra on the chart global sections. -/
@[instance_reducible] def comoduleAlgebra : ComoduleAlgebra k H ChartRing where
  coact := (coactionAlgHom E a).toLinearMap
  coassoc := by
    have h := coassoc_toLinearMap _ _ (eval_coassoc E a hmul)
    rw [comultiplication_specGroup, Bialgebra.toLinearMap_comulAlgHom] at h
    exact h
  lTensor_counit_comp_coact := by
    have h := counit_toLinearMap _ _ (eval_counit E a hone)
    rw [counit_specGroup, Bialgebra.toLinearMap_counitAlgHom] at h
    exact h
  coact_one := map_one (coactionAlgHom E a)
  coact_mul := map_mul (coactionAlgHom E a)

private theorem affineMap_identity : affineMap (AlgHom.id k H) = 𝟙 (affine (A := k) H) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (AlgHom.id k H).toRingHom) = 𝟙 _
  exact Spec.map_id _

/-- The affine orbit map is the right-action orbit morphism through Γ–Spec. -/
theorem orbitMap_eq (x : ChartRing →ₐ[k] k) :
    letI := comoduleAlgebra E a hone hmul
    AffineOrbitMap.orbitMap (H := H) x =
      (lift (affineMap ((Algebra.ofId k H).comp x) ≫ (ComponentAffine.globalIso E).inv)
        (𝟙 (affine (A := k) H)) ≫ a ≫ (ComponentAffine.globalIso E).hom).left := by
  let := comoduleAlgebra E a hone hmul
  have he := coactionAlgHom_evaluate E a ((Algebra.ofId k H).comp x) (AlgHom.id k H)
  rw [affineMap_identity] at he
  change (affineMap ((AffineOrbitMap.evalTensor (H := H) x).comp (coactionAlgHom E a))).left = _
  rw [show (AffineOrbitMap.evalTensor (H := H) x).comp (coactionAlgHom E a) = _ from he]
  exact congrArg Over.Hom.left (affineMap_coordinates ChartRing _)

end Hopf

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineChartRightCoaction
