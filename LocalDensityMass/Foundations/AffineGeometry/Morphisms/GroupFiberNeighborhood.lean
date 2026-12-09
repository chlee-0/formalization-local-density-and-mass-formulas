import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Pullback group, open neighborhood and entire base-valued point in
every scalar fibre. All projections and maps remain literal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace LocalDensityMass.GroupFiberNeighborhood
open AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R]
variable (K : Type u) [Field K] [Algebra A K]
attribute [local instance] Over.cartesianMonoidalCategory

def scalarBaseMap : Spec (.of K) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A K))

abbrev fiberObject : Over (Spec (.of K)) :=
  (Over.pullback (scalarBaseMap (A := A) K)).obj (affine (A := A) R)

/-- The same group base changes through the cartesian monoidal pullback. -/
def fiberGroup [GrpObj (affine (A := A) R)] : GrpObj (fiberObject (A := A) R K) :=
  Functor.grpObjObj (F := Over.pullback (scalarBaseMap (A := A) K))

/-- Repackaging the exact projection retains the same pulled-back group object. -/
def fiberProjectionGroup [GrpObj (affine (A := A) R)] :
    GrpObj (Over.mk (fiberObject (A := A) R K).hom) := by
  letI := fiberGroup (A := A) R K
  let e : fiberObject (A := A) R K ≅ Over.mk (fiberObject (A := A) R K).hom :=
    Over.isoMk (Iso.refl _) (by simp)
  exact GrpObj.ofIso e

/-- The finite presentation survives scalar pullback. -/
theorem fiber_finitePresentation [Algebra.FinitePresentation A R] :
    LocallyOfFinitePresentation (fiberObject (A := A) R K).hom := by
  have hf : LocallyOfFinitePresentation (affine (A := A) R).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  letI : LocallyOfFinitePresentation (affine (A := A) R).hom := hf
  change LocallyOfFinitePresentation
    (pullback.snd (affine (A := A) R).hom (scalarBaseMap (A := A) K))
  infer_instance

variable (V : Type u) [CommRing V] [Algebra A V] (ψ : R →ₐ[A] V) (η : V →ₐ[A] A)

/-- The smooth-open inclusion base changes as an entire scheme morphism. -/
def fiberInclusion : (fiberObject (A := A) V K).left ⟶ (fiberObject (A := A) R K).left :=
  ((Over.pullback (scalarBaseMap (A := A) K)).map (affineMap ψ)).left

theorem fiberInclusion_square : fiberInclusion (A := A) R K V ψ ≫ (fiberObject (A := A) R K).hom =
    (fiberObject (A := A) V K).hom :=
  ((Over.pullback (scalarBaseMap (A := A) K)).map (affineMap ψ)).w

/-- Open immersion survives on these same fibres. -/
theorem fiberInclusion_open [IsOpenImmersion (affineMap ψ).left] :
    IsOpenImmersion (fiberInclusion (A := A) R K V ψ) :=
  MorphismProperty.overPullbackMap (P := @IsOpenImmersion) _ _ inferInstance

/-- A-smoothness of the neighborhood gives its K-projection smoothness. -/
theorem openFiber_smooth [Algebra.Smooth A V] : Smooth (fiberObject (A := A) V K).hom := by
  have hf : Smooth (affine (A := A) V).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI : Smooth (affine (A := A) V).hom := hf
  change Smooth (pullback.snd (affine (A := A) V).hom (scalarBaseMap (A := A) K))
  infer_instance

/-- The entire A-valued point is a section of the neighborhood structure map. -/
theorem point_structure : Spec.map (CommRingCat.ofHom η.toRingHom) ≫
    (affine (A := A) V).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom η.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A V)) = _
  rw [← Spec.map_comp]
  have he : CommRingCat.ofHom (algebraMap A V) ≫ CommRingCat.ofHom η.toRingHom = 𝟙 (CommRingCat.of A) := by
    ext a
    exact η.commutes a
  rw [he, Spec.map_id]

/-- The scalar fibre point is constructed, not a nonemptiness certificate. -/
def openFiberPoint : Spec (.of K) ⟶ (fiberObject (A := A) V K).left :=
  pullback.lift (scalarBaseMap (A := A) K ≫ Spec.map (CommRingCat.ofHom η.toRingHom)) (𝟙 _)
    (by rw [Category.assoc, point_structure V η, Category.comp_id, Category.id_comp])

theorem openFiberPoint_fst : openFiberPoint (A := A) K V η ≫
    pullback.fst (affine (A := A) V).hom (scalarBaseMap (A := A) K) =
      scalarBaseMap (A := A) K ≫ Spec.map (CommRingCat.ofHom η.toRingHom) :=
  pullback.lift_fst _ _ _

theorem openFiberPoint_snd : openFiberPoint (A := A) K V η ≫ (fiberObject (A := A) V K).hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

include η in
/-- Every ALGEBRAICALLY CLOSED scalar fibre is smooth by the group translations. -/
theorem fiber_smooth [IsAlgClosed K] [GrpObj (affine (A := A) R)]
    [Algebra.FinitePresentation A R] [Algebra.Smooth A V] [IsOpenImmersion (affineMap ψ).left] :
    Smooth (fiberObject (A := A) R K).hom := by
  letI := fiberGroup (A := A) R K
  letI := fiberProjectionGroup (A := A) R K
  letI := fiber_finitePresentation (A := A) R K
  letI := fiberInclusion_open (A := A) R K V ψ
  haveI : Smooth (fiberInclusion (A := A) R K V ψ ≫ (fiberObject (A := A) R K).hom) := by
    rw [fiberInclusion_square]
    exact openFiber_smooth (A := A) K V
  letI : Nonempty (fiberObject (A := A) V K).left :=
    ⟨openFiberPoint (A := A) K V η (IsLocalRing.closedPoint K)⟩
  exact GroupSmoothFromNeighborhood.smooth_of_open _ (fiberInclusion (A := A) R K V ψ)

/-- Tensor coordinates represent the pullback projection with right K-scalars. -/
def tensorOverIso :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    fiberObject (A := A) R K ≅ affine (A := K) (R ⊗[A] K) := by
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  exact Over.isoMk (pullbackSpecIso A R K) (pullbackSpecIso_hom_snd A R K)

/-- The entire tensor isomorphism retains the K-structure projection. -/
theorem tensorOverIso_inv_projection :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    (tensorOverIso (A := A) R K).inv.left ≫ (fiberObject (A := A) R K).hom =
      (affine (A := K) (R ⊗[A] K)).hom := by
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  exact (tensorOverIso (A := A) R K).inv.w

/-- The whole right scalar tensor group comes from the same pullback group. -/
def tensorGroup [GrpObj (affine (A := A) R)] :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    GrpObj (affine (A := K) (R ⊗[A] K)) := by
  letI := fiberGroup (A := A) R K
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  exact GrpObj.ofIso (tensorOverIso (A := A) R K)

include η in
/-- Smoothness is transported to the right tensor algebra, not a separate fibre model. -/
theorem tensor_smooth [IsAlgClosed K] [GrpObj (affine (A := A) R)]
    [Algebra.FinitePresentation A R] [Algebra.Smooth A V] [IsOpenImmersion (affineMap ψ).left] :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    Algebra.Smooth K (R ⊗[A] K) := by
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  letI := fiber_smooth (A := A) R K V ψ η
  have hs : Smooth (affine (A := K) (R ⊗[A] K)).hom := by
    rw [← tensorOverIso_inv_projection (A := A) R K]
    exact MorphismProperty.comp_mem @Smooth _ _
      (SmoothOfRelativeDimension.smooth 0 (tensorOverIso (A := A) R K).inv.left) inferInstance
  exact RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)

end LocalDensityMass.GroupFiberNeighborhood
