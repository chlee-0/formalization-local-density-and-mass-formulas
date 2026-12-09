import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisCoordinatesCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisRecoveryCore
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Base-field coordinates and their true geometric triangle.
All coordinates are recovered from fixed tensors, including nonreduced sources. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Geometric invariant coordinates lie in the full fixed algebra. -/
def fixedCoordinates : invariantAlgebra (K := K) E →ₐ[k]
    TensorFixedScalar.fixedAlgebra (k := k) (K := K) (S := NaiveOrthogonal.globalRing E) where
  toFun f := ⟨tensorCoordinates E f.val,fun σ => by
    rw [tensorCoordinates_scalar]
    exact congrArg (tensorCoordinates E) (f.property σ)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  commutes' a := Subtype.ext ((tensorCoordinates E).restrictScalars k |>.commutes a)

/-- Base-field Gamma coordinates, without a coordinate preimage certificate. -/
def descendedCoordinates : invariantAlgebra (K := K) E →ₐ[k] NaiveOrthogonal.globalRing E :=
  TensorFixedScalar.fixedAlgebraEquiv.symm.toAlgHom.comp (fixedCoordinates E)

/-- Every coordinate extends to the same entire geometric coordinate. -/
theorem descendedCoordinates_include (f : invariantAlgebra (K := K) E) :
    Algebra.TensorProduct.includeRight (R := k) (A := K) (descendedCoordinates (K := K) E f) =
      tensorCoordinates E f.val := by
  have h := TensorFixedScalar.fixedAlgebraEquiv.apply_symm_apply (fixedCoordinates E f)
  exact congrArg Subtype.val h

/-- The whole descended inclusion is injective; no reducedness is assumed. -/
theorem descendedCoordinates_injective : Function.Injective (descendedCoordinates (K := K) E) := by
  intro f g h
  apply Subtype.ext
  apply tensorCoordinates_injective E
  rw [← descendedCoordinates_include E f,← descendedCoordinates_include E g,h]

/-- Left scalar extension of the recovered coordinate map. -/
def scalarCoordinates : K ⊗[k] invariantAlgebra (K := K) E →ₐ[K]
    K ⊗[k] NaiveOrthogonal.globalRing E :=
  Algebra.TensorProduct.map (AlgHom.id K K) (descendedCoordinates (K := K) E)

/-- All tensors retain the entire scalar-extension square. -/
theorem scalarCoordinates_square : scalarCoordinates (K := K) E =
    (tensorCoordinates E).comp (scalarRecoveryEquiv (K := K) E).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a f =>
    change a ⊗ₜ[k] descendedCoordinates (K := K) E f =
      tensorCoordinates E (scalarRecoveryEquiv (K := K) E (a ⊗ₜ[k] f))
    have hv : scalarRecoveryEquiv (K := K) E (a ⊗ₜ[k] f) = a • f.val := by funext c; rfl
    rw [hv,map_smul,← descendedCoordinates_include E f]
    simp only [Algebra.TensorProduct.includeRight_apply,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one]
  | add x y hx hy => simpa only [map_add,AlgHom.comp_apply] using congrArg₂ (·+·) hx hy

/-- Base-field projection into same invariant candidate. -/
def componentProjection : E ⟶ invariantScheme (K := K) E :=
  (ComponentAffine.globalIso E).hom ≫ AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E)


omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- Every geometric point has its same class in tensor coordinates. -/
theorem tensorPrimeClass_point (p : ComponentPointGroup.Points (fibre (K := K) E)) :
    tensorPrimeClass E ((tensorIso E).hom.left (p.left (IsLocalRing.closedPoint K))) =
      ComponentPointGroup.projection (fibre E) p := by
  change (ComponentPointGroup.classesEquiv (fibre E)).symm
    (ConnectedComponents.mk ((tensorIso E).inv.left ((tensorIso E).hom.left _))) = _
  rw [← Scheme.Hom.comp_apply]
  simp only [← Over.comp_left,Iso.hom_inv_id,Over.id_left]
  change (ComponentPointGroup.classesEquiv (fibre E)).symm
    ((ComponentPointGroup.classesEquiv (fibre E)) (ComponentPointGroup.projection (fibre E) p)) = _
  exact (ComponentPointGroup.classesEquiv (fibre E)).symm_apply_apply _

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- All field-point coefficients of the tensor projection are retained. -/
theorem tensorProjection_point (p : ComponentPointGroup.Points (fibre (K := K) E)) :
    p ≫ (tensorIso E).hom ≫ AffineEtaleReduction.affineMap (tensorCoordinates E) =
      FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection (fibre E) p) := by
  apply SemilinearPointFamily.points_ext
  intro f
  rw [← Category.assoc,ComponentAffine.fieldPointCoordinates_postcompose,
    FiniteFunctionGroup.evaluationPoint_coordinates]
  change ComponentAffine.fieldPointCoordinates (p ≫ (tensorIso E).hom) (tensorCoordinates E f) = _
  rw [tensorCoordinates,FiniteComponentIdempotents.splitAlgebraMap_evaluation]
  congr 1
  change tensorPrimeClass E ((Spec.map (CommRingCat.ofHom
    (ComponentAffine.fieldPointCoordinates (p ≫ (tensorIso E).hom)).toRingHom))
      (⟨⊥,inferInstance⟩ : PrimeSpectrum K)) = _
  rw [ComponentAffine.fieldPointCoordinates_spec]
  have hb : (⟨⊥,inferInstance⟩ : PrimeSpectrum K) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  rw [hb]
  exact tensorPrimeClass_point E p

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- Whole tensor projection is the retained old geometric projection.
Split-map detection retains the full nonreduced coordinate ring. -/
theorem tensorProjection_triangle :
    (tensorIso (K := K) E).hom ≫ AffineEtaleReduction.affineMap (tensorCoordinates E) =
      GeometricComponentModel.projection (fibre E) := by
  apply GeometricComponentModel.split_scheme_maps_ext (fibre E)
  intro p
  rw [tensorProjection_point,GeometricComponentModel.projection_point]

/-- True projection base change, with the old geometric component model
and the same invariant candidate. This is not a supplied descent diagram. -/
theorem componentProjection_geometric_triangle :
    GeometricComponentModel.projection (fibre (K := K) E) ≫ (geometricRecoveryIso E).hom =
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map (componentProjection (K := K) E) := by
  have hf : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (componentProjection (K := K) E)).left ≫
      pullback.fst (invariantScheme (K := K) E).hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
    pullback.fst E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) ≫
      (componentProjection (K := K) E).left := by exact pullback.lift_fst _ _ _
  have hs : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (componentProjection (K := K) E)).left ≫
      pullback.snd (invariantScheme (K := K) E).hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
    pullback.snd E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) := by
    exact pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left,Category.assoc,geometricRecoveryIso_fst,hf]
    rw [← tensorProjection_triangle E]
    change ((tensorIso E).hom.left ≫ Spec.map (CommRingCat.ofHom (tensorCoordinates E).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) =
        pullback.fst E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K) ≫
          (ComponentAffine.globalIso E).hom.left ≫
            Spec.map (CommRingCat.ofHom (descendedCoordinates (K := K) E).toRingHom)
    apply (cancel_epi (tensorIso E).inv.left).mp
    rw [← Category.assoc,← Category.assoc,← Over.comp_left,Iso.inv_hom_id,
      Over.id_left,Category.id_comp,← Spec.map_comp]
    rw [← Category.assoc,← Category.assoc,tensorIso_inv_fst]
    have hi : (ComponentAffine.globalIso E).inv.left ≫ (ComponentAffine.globalIso E).hom.left = 𝟙 _ := by
      rw [← Over.comp_left,Iso.inv_hom_id]
      rfl
    simp only [Category.assoc]
    rw [← Category.assoc (ComponentAffine.globalIso E).inv.left (ComponentAffine.globalIso E).hom.left,
      hi,Category.id_comp,← Spec.map_comp]
    congr 1
    ext f
    exact (descendedCoordinates_include E f).symm
  · rw [Over.comp_left,Category.assoc,geometricRecoveryIso_snd,hs]
    exact (GeometricComponentModel.projection (fibre E)).w


/-- The descended projection has exact old geometric component fibres. -/
theorem componentProjection_geometric_fibres (x y : (fibre (K := K) E).left) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (componentProjection (K := K) E)).left x =
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
        (componentProjection (K := K) E)).left y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [← componentProjection_geometric_triangle,Over.comp_left]
  change (geometricRecoveryIso E).hom.left ((GeometricComponentModel.projection (fibre E)).left x) =
    (geometricRecoveryIso E).hom.left ((GeometricComponentModel.projection (fibre E)).left y) ↔ _
  exact (geometricRecoveryIso E).hom.left.homeomorph.injective.eq_iff.trans
    (GeometricComponentModel.projection_fibres (fibre E) x y)

/-- The geometric projection covers all primes. -/
theorem componentProjection_geometric_surjective : Surjective
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map (componentProjection (K := K) E)).left := by
  rw [← componentProjection_geometric_triangle,Over.comp_left]
  letI : Surjective (GeometricComponentModel.projection (fibre (K := K) E)).left :=
    ⟨GeometricComponentModel.projection_surjective _⟩
  infer_instance

/-- Field pullback surjectivity reflects coverage of all primes. -/
theorem componentProjection_surjective : Surjective (componentProjection (K := K) E).left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  haveI : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  haveI : Surjective (pullback.fst (invariantScheme (K := K) E).hom b) :=
    inferInstance
  letI := componentProjection_geometric_surjective (K := K) E
  have h : ((Over.pullback b).map (componentProjection (K := K) E)).left ≫
      pullback.fst (invariantScheme (K := K) E).hom b = pullback.fst E.hom b ≫ (componentProjection (K := K) E).left := by
    exact pullback.lift_fst _ _ _
  haveI : Surjective (pullback.fst E.hom b ≫ (componentProjection (K := K) E).left) := by
    rw [← h]
    infer_instance
  exact Surjective.of_comp (pullback.fst E.hom b) (componentProjection (K := K) E).left

/-- Finite reduced invariant algebra gives flat coordinates by
semisimple lifting, without any reducedness or flatness certificate. -/
theorem descendedCoordinates_flat : (descendedCoordinates (K := K) E).toRingHom.Flat := by
  letI := (invariantAlgebra_finiteEtale (K := K) E).1
  letI : IsReduced (invariantAlgebra (K := K) E) :=
    isReduced_of_injective (invariantAlgebra (K := K) E).val.toRingHom Subtype.val_injective
  letI : IsArtinianRing (invariantAlgebra (K := K) E) := IsArtinianRing.of_finite k _
  letI := IsArtinianRing.isSemisimpleRing_of_isReduced (invariantAlgebra (K := K) E)
  letI : Algebra (invariantAlgebra (K := K) E) (NaiveOrthogonal.globalRing E) :=
    (descendedCoordinates (K := K) E).toAlgebra
  exact TensorFixedScalar.semisimple_flat

/-- Projection has genuinely faithfully flat coordinate algebra. -/
theorem descendedCoordinates_faithfullyFlat :
    letI : Algebra (invariantAlgebra (K := K) E) (NaiveOrthogonal.globalRing E) :=
      (descendedCoordinates (K := K) E).toAlgebra
    Module.FaithfullyFlat (invariantAlgebra (K := K) E) (NaiveOrthogonal.globalRing E) := by
  letI : Algebra (invariantAlgebra (K := K) E) (NaiveOrthogonal.globalRing E) :=
    (descendedCoordinates (K := K) E).toAlgebra
  letI : Module.Flat (invariantAlgebra (K := K) E) (NaiveOrthogonal.globalRing E) :=
    descendedCoordinates_flat E
  letI := componentProjection_surjective (K := K) E
  haveI : Surjective ((ComponentAffine.globalIso E).hom.left ≫
      Spec.map (CommRingCat.ofHom (descendedCoordinates (K := K) E).toRingHom)) :=
    componentProjection_surjective (K := K) E
  haveI : Surjective (Spec.map (CommRingCat.ofHom (descendedCoordinates (K := K) E).toRingHom)) :=
    Surjective.of_comp (ComponentAffine.globalIso E).hom.left _
  exact Module.FaithfullyFlat.of_comap_surjective
    (Spec.map (CommRingCat.ofHom (descendedCoordinates (K := K) E).toRingHom)).surjective

end LocalDensityMass.ComponentGalois
