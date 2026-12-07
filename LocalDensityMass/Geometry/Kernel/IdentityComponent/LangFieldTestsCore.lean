import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentTensorPointsCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalPointScalar
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]
local instance langPointRight : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
/-- Entire algebra coordinates inside the same right tensor point. -/
def baseCoordinates (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K))) : B →ₐ[k] K :=
  ((ComponentAffine.fieldPointCoordinates q).restrictScalars k).comp Algebra.TensorProduct.includeLeft

/-- All pure tensor coefficients of an arbitrary field point. -/
theorem tensorPoint_tmul (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K))) (b : B) (a : K) :
    ComponentAffine.fieldPointCoordinates q (b ⊗ₜ[k] a) = a * baseCoordinates q b := by
  have he : b ⊗ₜ[k] a = algebraMap K (B ⊗[k] K) a * (b ⊗ₜ[k] (1 : K)) := by
    change b ⊗ₜ[k] a = (1 ⊗ₜ[k] a) * (b ⊗ₜ[k] (1 : K))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [he, map_mul, AlgHom.commutes]
  rfl
end LocalDensityMass.RationalPointScalar
namespace LocalDensityMass.KernelPoint
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (E : Type u) [Field E] [Algebra k E]
variable (B : Type u) [CommRing B] [Algebra k B]
variable [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance langTestRight : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance langTestGroup : GrpObj (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B E
/-- Equality of the two field-test structure maps. -/
def fieldTestIso : AffineEtaleReduction.affine (A := k) E ≅
    Over.mk ((𝟙_ (Over (Spec (.of E)))).hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) E) :=
  ScalarFiber.testMapIso _ _ (by change _ = 𝟙 _ ≫ _; rw [Category.id_comp]; rfl)

/-- Same scalar group points are base-field test points, through pullbacks. -/
def fieldTests : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) ≃*
    (AffineEtaleReduction.affine (A := k) E ⟶ AffineEtaleReduction.affine (A := k) B) :=
  (ComponentFieldGroup.tensorPoints (A := k) B E (𝟙_ _)).trans
    (ScalarFiber.preIsoPoints _ (fieldTestIso E))

/-- The complete first Spec projection is retained. -/
theorem fieldTests_left (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (B ⊗[k] E))) :
    (fieldTests E B p).left = p.left ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] E)) := by
  change 𝟙 _ ≫ (ComponentFieldGroup.tensorPoints (A := k) B E (𝟙_ _) p).left = _
  rw [Category.id_comp, ComponentFieldGroup.tensorPoints_left]

/-- Every coefficient is the field-test coefficient. -/
theorem fieldTests_coordinates (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (B ⊗[k] E))) :
    AffineEtaleReduction.coordinates B (fieldTests E B p) = RationalPointScalar.baseCoordinates p := by
  have h : CommRingCat.ofHom (AffineEtaleReduction.coordinates B (fieldTests E B p)).toRingHom =
      CommRingCat.ofHom (RationalPointScalar.baseCoordinates p).toRingHom := by
    apply Spec.map_injective
    change Spec.map (Spec.preimage (fieldTests E B p).left) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] E) ≫
        CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom)
    rw [Spec.map_preimage, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec, fieldTests_left]
  exact AlgHom.ext (fun b => congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of E => f b) h)
end LocalDensityMass.KernelPoint
