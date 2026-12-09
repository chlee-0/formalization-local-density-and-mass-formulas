import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroups
import LocalDensityMass.Foundations.FlatDescent.SemilinearTensorTowers
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerGroup

/-! Field restriction and scalar twists on every test. Whole point groups
are compared through test isomorphisms and entire projections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FieldTestTower
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {K E : Type u} [Field K] [Field E] [Algebra K E]

def restrictTest (X : Over (Spec (.of E))) : Over (Spec (.of K)) :=
  Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E)

def restrictTestMap {X Y : Over (Spec (.of E))} (q : X ⟶ Y) :
    restrictTest (K := K) X ⟶ restrictTest (K := K) Y := Over.homMk q.left (by
  change q.left ≫ (Y.hom ≫ _) = X.hom ≫ _
  rw [← Category.assoc]
  exact congrArg (fun g => g ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E)
    (show q.left ≫ Y.hom = X.hom from q.w))

variable {a : Type u} [Field a] [Algebra a K] [Algebra a E]

/-- Compatible field scalars retain their entire forward Spec square. -/
theorem field_square (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x)) :
    (TensorScalarComponent.fieldIso τ).hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E =
      GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ (TensorScalarComponent.fieldIso σ).hom := by
  change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
    Spec.map (CommRingCat.ofHom (algebraMap K E)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact h x

/-- Genuine comparison of the two twisted restricted tests; same entire scheme. -/
def restrictionTwistIso (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x)) (X : Over (Spec (.of E))) :
    restrictTest (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X) ≅
      ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso σ) (restrictTest X) :=
  ScalarFiber.testMapIso _ _ (by
    change (X.hom ≫ _) ≫ _ = (X.hom ≫ _) ≫ _
    rw [Category.assoc, field_square σ τ h, Category.assoc])

/-- Every test morphism retains the full scalar-restriction comparison. -/
theorem restrictionTwistIso_natural (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x))
    {X Y : Over (Spec (.of E))} (q : X ⟶ Y) :
    restrictTestMap (K := K) (ScalarFiber.shiftedTestMap (TensorScalarComponent.fieldIso τ) q) ≫
      (restrictionTwistIso σ τ h Y).hom =
    (restrictionTwistIso σ τ h X).hom ≫ ScalarFiber.shiftedTestMap
      (TensorScalarComponent.fieldIso σ) (restrictTestMap (K := K) q) := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

variable (GK : Over (Spec (.of K))) (GE : Over (Spec (.of E))) [GrpObj GK] [GrpObj GE]

/-- Whole scalar/restriction point equality, using point MulEquivs/projections. -/
theorem points_square (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x))
    (r : ∀ X, (X ⟶ GE) ≃* (restrictTest X ⟶ GK))
    (tK : ∀ X, (X ⟶ GK) ≃* (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso σ) X ⟶ GK))
    (tE : ∀ X, (X ⟶ GE) ≃* (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X ⟶ GE))
    (i : GE.left ⟶ GK.left) (eK : GK.left ⟶ GK.left) (eE : GE.left ⟶ GE.left)
    (hr : ∀ X p, (r X p).left = p.left ≫ i)
    (hK : ∀ X p, (tK X p).left = p.left ≫ eK)
    (hE : ∀ X p, (tE X p).left = p.left ≫ eE)
    (hs : eE ≫ i = i ≫ eK) (X : Over (Spec (.of E))) (p : X ⟶ GE) :
    r (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X) (tE X p) =
      ScalarFiber.preIsoPoints GK (restrictionTwistIso σ τ h X) (tK (restrictTest X) (r X p)) := by
  apply Over.OverMorphism.ext
  change (r _ (tE X p)).left = 𝟙 X.left ≫ (tK _ (r X p)).left
  let q := tK (restrictTest X) (r X p)
  have h0 := hr (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X) (tE X p)
  have h1 := congrArg (fun g => g ≫ i) (hE X p)
  have h2 := Category.assoc p.left eE i
  have h3 := congrArg (fun g => p.left ≫ g) hs
  have h4 := (Category.assoc p.left i eK).symm
  have h5 := congrArg (fun g => g ≫ eK) (hr X p).symm
  have h6 := (hK (restrictTest X) (r X p)).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
    (h6.trans (Category.id_comp q.left).symm))))))

/-- The entire retained group-equivalence families form the scalar tower square. -/
theorem equiv_square (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E)
    (h : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x))
    (r : ∀ X, (X ⟶ GE) ≃* (restrictTest X ⟶ GK))
    (tK : ∀ X, (X ⟶ GK) ≃* (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso σ) X ⟶ GK))
    (tE : ∀ X, (X ⟶ GE) ≃* (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X ⟶ GE))
    (i : GE.left ⟶ GK.left) (eK : GK.left ⟶ GK.left) (eE : GE.left ⟶ GE.left)
    (hr : ∀ X p, (r X p).left = p.left ≫ i)
    (hK : ∀ X p, (tK X p).left = p.left ≫ eK)
    (hE : ∀ X p, (tE X p).left = p.left ≫ eE)
    (hs : eE ≫ i = i ≫ eK) (X : Over (Spec (.of E))) :
    (tE X).trans (r (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)) =
      (r X).trans ((tK (restrictTest X)).trans
        (ScalarFiber.preIsoPoints GK (restrictionTwistIso σ τ h X))) := by
  apply MulEquiv.ext
  exact points_square GK GE σ τ h r tK tE i eK eE hr hK hE hs X

section ThreeFields
variable {T : Type u} [Field T] [Algebra K T] [Algebra E T] [IsScalarTower K E T]

/-- Direct and iterated field restriction have a whole-test structure iso. -/
def tripleRestrictionIso (X : Over (Spec (.of T))) :
    restrictTest (K := K) X ≅ restrictTest (K := K) (restrictTest (K := E) X) :=
  ScalarFiber.testMapIso _ _ (by
    change X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) T =
      (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := E) T) ≫
        GroupFiberNeighborhood.scalarBaseMap (A := K) E
    rw [Category.assoc, ComponentFieldGroup.scalarBaseMap_tower])

/-- Every test morphism retains the entire direct/iterated restriction comparison. -/
theorem tripleRestrictionIso_natural {X Y : Over (Spec (.of T))} (q : X ⟶ Y) :
    restrictTestMap (K := K) q ≫ (tripleRestrictionIso (K := K) (E := E) Y).hom =
      (tripleRestrictionIso (K := K) (E := E) X).hom ≫
        restrictTestMap (K := K) (restrictTestMap (K := E) q) := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

variable (GT : Over (Spec (.of T))) [GrpObj GT]

/-- Direct and iterated point recovery agree on every whole point. -/
theorem points_three_fields
    (rKE : ∀ X, (X ⟶ GE) ≃* (restrictTest X ⟶ GK))
    (rET : ∀ X, (X ⟶ GT) ≃* (restrictTest X ⟶ GE))
    (rKT : ∀ X, (X ⟶ GT) ≃* (restrictTest X ⟶ GK))
    (iKE : GE.left ⟶ GK.left) (iET : GT.left ⟶ GE.left) (iKT : GT.left ⟶ GK.left)
    (hKE : ∀ X p, (rKE X p).left = p.left ≫ iKE)
    (hET : ∀ X p, (rET X p).left = p.left ≫ iET)
    (hKT : ∀ X p, (rKT X p).left = p.left ≫ iKT)
    (hs : iET ≫ iKE = iKT) (X : Over (Spec (.of T))) (p : X ⟶ GT) :
    rKT X p = ScalarFiber.preIsoPoints GK (tripleRestrictionIso (K := K) (E := E) X)
      (rKE (restrictTest X) (rET X p)) := by
  apply Over.OverMorphism.ext
  change (rKT X p).left = 𝟙 X.left ≫ (rKE _ (rET X p)).left
  let q := rKE (restrictTest X) (rET X p)
  have h0 := hKT X p
  have h1 := congrArg (fun g => p.left ≫ g) hs.symm
  have h2 := (Category.assoc p.left iET iKE).symm
  have h3 := congrArg (fun g => g ≫ iKE) (hET X p).symm
  have h4 := (hKE (restrictTest X) (rET X p)).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans
    (Category.id_comp q.left).symm))))

/-- Complete three-field equality of the same group point MulEquivs. -/
theorem equiv_three_fields
    (rKE : ∀ X, (X ⟶ GE) ≃* (restrictTest X ⟶ GK))
    (rET : ∀ X, (X ⟶ GT) ≃* (restrictTest X ⟶ GE))
    (rKT : ∀ X, (X ⟶ GT) ≃* (restrictTest X ⟶ GK))
    (iKE : GE.left ⟶ GK.left) (iET : GT.left ⟶ GE.left) (iKT : GT.left ⟶ GK.left)
    (hKE : ∀ X p, (rKE X p).left = p.left ≫ iKE)
    (hET : ∀ X p, (rET X p).left = p.left ≫ iET)
    (hKT : ∀ X p, (rKT X p).left = p.left ≫ iKT)
    (hs : iET ≫ iKE = iKT) (X : Over (Spec (.of T))) :
    rKT X = (rET X).trans ((rKE (restrictTest X)).trans
      (ScalarFiber.preIsoPoints GK (tripleRestrictionIso (K := K) (E := E) X))) := by
  apply MulEquiv.ext
  exact points_three_fields GK GE GT rKE rET rKT iKE iET iKT hKE hET hKT hs X
end ThreeFields
end LocalDensityMass.FieldTestTower

namespace LocalDensityMass.SemilinearTower
universe u
variable {k K E T B : Type u} [Field k] [Field K] [Field E] [Field T]
  [Algebra k K] [Algebra k E] [Algebra k T] [Algebra K E] [Algebra K T] [Algebra E T]
  [IsScalarTower k K E] [IsScalarTower k K T] [IsScalarTower k E T] [IsScalarTower K E T]
  [CommRing B] [Algebra k B]
local instance fieldTestMiddleRight : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestFurtherRight : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestFinalRight : Algebra T (B ⊗[k] T) := Algebra.TensorProduct.rightAlgebra

/-- Entire tensor inclusions compose through the field tower. -/
theorem inclusion_comp :
    (inclusion (k := k) (K := E) (E := T) (B := B)).comp
      (inclusion (k := k) (K := K) (E := E) (B := B)) =
    inclusion (k := k) (K := K) (E := T) (B := B) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  | tmul b a =>
    change inclusion (K := E) (E := T) (inclusion (K := K) (E := E) (b ⊗ₜ[k] a)) = _
    rw [inclusion_tmul, inclusion_tmul, inclusion_tmul]
    exact congrArg (fun c => b ⊗ₜ[k] c) (IsScalarTower.algebraMap_apply K E T a).symm
end LocalDensityMass.SemilinearTower

namespace LocalDensityMass.FieldTestTower
universe u
variable {a K E T : Type u} [Field a] [Field K] [Field E] [Field T]
  [Algebra a K] [Algebra a E] [Algebra a T] [Algebra K E] [Algebra K T] [Algebra E T]
  [IsScalarTower K E T]

/-- Ordinary adjacent scalar compatibility derives the complete three-field compatibility. -/
theorem compatible_three_fields (σ : K ≃ₐ[a] K) (τ : E ≃ₐ[a] E) (υ : T ≃ₐ[a] T)
    (hKE : ∀ x, τ (algebraMap K E x) = algebraMap K E (σ x))
    (hET : ∀ x, υ (algebraMap E T x) = algebraMap E T (τ x)) (x : K) :
    υ (algebraMap K T x) = algebraMap K T (σ x) := by
  rw [IsScalarTower.algebraMap_apply K E T, hET, hKE,
    ← IsScalarTower.algebraMap_apply K E T]
end LocalDensityMass.FieldTestTower
