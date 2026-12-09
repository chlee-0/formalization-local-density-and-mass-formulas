import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupIso
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisActionCore

/-! Geometric coordinate naturality and base-field source descent.
The finite-etale invariant candidates are retained. No quotient witness is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open TopologicalSpace
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- True Gamma scalar extension, with the left field algebra. -/
def tensorIso : fibre (K := K) E ≅
    AffineEtaleReduction.affine (A := K) (K ⊗[k] NaiveOrthogonal.globalRing E) :=
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).mapIso
    (ComponentAffine.globalIso E)).trans (LeftTensorGroup.iso (NaiveOrthogonal.globalRing E) K)

omit [IsAlgClosed K] [GrpObj E] [LocallyOfFiniteType E.hom] in
/-- Entire first projection retains all Gamma coordinates. -/
theorem tensorIso_inv_fst : (tensorIso (K := K) E).inv.left ≫
    pullback.fst E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : NaiveOrthogonal.globalRing E →ₐ[k]
          K ⊗[k] NaiveOrthogonal.globalRing E).toRingHom) ≫
        (ComponentAffine.globalIso E).inv.left := by
  change ((LeftTensorGroup.iso (NaiveOrthogonal.globalRing E) K).inv.left ≫
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (ComponentAffine.globalIso E).inv).left) ≫ _ = _
  have hf : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (ComponentAffine.globalIso E).inv).left ≫
      pullback.fst E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
    pullback.fst (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := k) K) ≫ (ComponentAffine.globalIso E).inv.left := by
    exact pullback.lift_fst _ _ _
  rw [Category.assoc,hf,← Category.assoc,LeftTensorGroup.iso_inv_fst]

omit [IsAlgClosed K] [GrpObj E] [LocallyOfFiniteType E.hom] in
/-- Both projections identify the tensor scalar map with the geometric scalar automorphism. -/
theorem tensorScalar_spec (σ : K ≃ₐ[k] K) :
    Spec.map (CommRingCat.ofHom (TensorFixedScalar.scalarEquiv
      (S := NaiveOrthogonal.globalRing E) σ).toRingHom) ≫ (tensorIso E).inv.left =
      (tensorIso E).inv.left ≫ (scalarIso E σ).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,scalarIso,ScalarFiber.iso_hom,ScalarFiber.map_fst,
      tensorIso_inv_fst,← Category.assoc,← Spec.map_comp]
    congr 1
    congr 1
    ext s
    change σ 1 ⊗ₜ[k] s = 1 ⊗ₜ[k] s
    rw [map_one]
  · rw [Category.assoc,Category.assoc,scalarIso,ScalarFiber.iso_hom,ScalarFiber.map_snd]
    have hw := (tensorIso (K := K) E).inv.w
    change (tensorIso E).inv.left ≫ pullback.snd E.hom _ =
      Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] NaiveOrthogonal.globalRing E))) at hw
    rw [hw,← Category.assoc,hw,← Spec.map_comp]
    change Spec.map _ = _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp]
    congr 1

/-- Class of every prime in the tensor ring. -/
def tensorPrimeClass (p : PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E)) : Labels (K := K) E :=
  (ComponentPointGroup.classesEquiv (fibre E)).symm
    (ConnectedComponents.mk ((tensorIso E).inv.left p))

theorem tensorPrimeClass_continuous : Continuous (tensorPrimeClass (K := K) E) := by
  letI := GeometricComponentModel.noetherian (fibre (K := K) E)
  letI : DiscreteTopology (ConnectedComponents (fibre (K := K) E).left) :=
    connectedComponents_discrete _
  exact continuous_of_discreteTopology.comp
    (ConnectedComponents.continuous_coe.comp (tensorIso E).inv.left.continuous)

theorem tensorPrimeClass_surjective : Function.Surjective (tensorPrimeClass (K := K) E) :=
  (ComponentPointGroup.classesEquiv (fibre E)).symm.surjective.comp
    (ConnectedComponents.surjective_coe.comp (tensorIso E).inv.left.homeomorph.surjective)

/-- All prime classes follow the same component automorphism. -/
theorem tensorPrimeClass_scalar (σ : K ≃ₐ[k] K)
    (p : PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E)) :
    tensorPrimeClass E (PrimeSpectrum.comap (TensorFixedScalar.scalarEquiv σ).toRingHom p) =
      componentMulEquiv E σ (tensorPrimeClass E p) := by
  apply (ComponentPointGroup.classesEquiv (fibre E)).injective
  change _ = ComponentPointGroup.classesEquiv (fibre E)
    (componentEquiv E σ (tensorPrimeClass E p))
  rw [componentEquiv_classes]
  simp only [tensorPrimeClass,Equiv.apply_symm_apply]
  exact congrArg ConnectedComponents.mk
    (congrArg (fun f : Spec (CommRingCat.of (K ⊗[k] NaiveOrthogonal.globalRing E)) ⟶
      (fibre (K := K) E).left => f p) (tensorScalar_spec E σ))

/-- Entire geometric component coordinates constructed on the tensor ring. -/
def tensorCoordinates : (Labels (K := K) E → K) →ₐ[K] K ⊗[k] NaiveOrthogonal.globalRing E :=
  FiniteComponentIdempotents.splitAlgebraMap (tensorPrimeClass E) (tensorPrimeClass_continuous E)

theorem tensorCoordinates_injective : Function.Injective (tensorCoordinates (K := K) E) :=
  FiniteComponentIdempotents.splitAlgebraMap_injective _ _ (tensorPrimeClass_surjective E)

/-- Entire coordinate/Galois square, including nilpotents in the source ring. -/
theorem tensorCoordinates_scalar (σ : K ≃ₐ[k] K) (f : Labels (K := K) E → K) :
    TensorFixedScalar.scalarEquiv σ (tensorCoordinates E f) =
      tensorCoordinates E (functionRepresentation E σ f) := by
  have hc (a : K) : TensorFixedScalar.scalarEquiv (S := NaiveOrthogonal.globalRing E) σ
      (algebraMap K (K ⊗[k] NaiveOrthogonal.globalRing E) a) =
        algebraMap K (K ⊗[k] NaiveOrthogonal.globalRing E) (σ a) := rfl
  exact FiniteComponentIdempotents.splitAlgebraMap_scalar
    (R := K ⊗[k] NaiveOrthogonal.globalRing E) (k := k) (K := K)
    (tensorPrimeClass E) (tensorPrimeClass_continuous E)
    (TensorFixedScalar.scalarEquiv σ).toRingEquiv σ (componentMulEquiv E σ).toEquiv
    hc (tensorPrimeClass_scalar E σ) f

end LocalDensityMass.ComponentGalois
