import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueTestCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphismCore

/-! Whole base-field component comparison equations from label maps and all invariant coefficients. No group-compatibility certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [GrpObj H]
  [IsAffine E.left] [IsAffine H.left] [LocallyOfFiniteType E.hom] [LocallyOfFiniteType H.hom]
local instance comparisonSourceLabels : Group (Labels (K := K) E) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) E))
local instance comparisonTargetLabels : Group (Labels (K := K) H) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) H))
local instance comparisonSourceTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)) := targetGroup (K := K) E
local instance comparisonTargetTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) H)) := targetGroup (K := K) H
variable (φ : invariantAlgebra (K := K) H →ₐ[k] invariantAlgebra (K := K) E)
  (e : Labels (K := K) E →* Labels (K := K) H)
  (hφ : ∀ f c, (φ f).val c = f.val (e c))

include hφ in
/-- Entire counit square from identity and all coefficients. -/
theorem comparison_counit : (counit (K := K) E).comp φ = counit (K := K) H := by
  apply AlgHom.ext
  intro f
  apply (algebraMap k K).injective
  rw [AlgHom.comp_apply,counit_coefficient,counit_coefficient,hφ,map_one]

include hφ in
/-- Both whole tensor factors retain every coefficient. -/
theorem comparison_pair (w : invariantAlgebra (K := K) H ⊗[k] invariantAlgebra (K := K) H)
    (c d : Labels (K := K) E) :
    pairCoordinates (K := K) E (Algebra.TensorProduct.map φ φ w) (c,d) = pairCoordinates (K := K) H w (e c,e d) :=
  ComponentCoordinate.tensorMap_coordinate (invariantAlgebra (K := K) H).val
    (invariantAlgebra (K := K) E).val (invariantAlgebra (K := K) E).val
    (pairCoordinates (K := K) H) (pairCoordinates (K := K) E) (pairCoordinates_tmul H) (pairCoordinates_tmul E)
    φ φ e e hφ hφ w c d

include hφ in
/-- Entire comultiplication square, without a compatibility premise. -/
theorem comparison_comultiplication : (delta (K := K) E).comp φ =
    (Algebra.TensorProduct.map φ φ).comp (delta (K := K) H) := by
  apply AlgHom.ext
  intro f
  apply pairCoordinates_injective E
  funext p
  rcases p with ⟨c,d⟩
  simp only [AlgHom.comp_apply,comparison_pair E H φ e hφ,delta_coefficient,hφ,map_mul]

include hφ in
/-- The same base-field coordinate map is a group morphism. -/
theorem comparison_isMonHom :
    letI := targetGroup (K := K) E
    letI := targetGroup (K := K) H
    IsMonHom (AffineEtaleReduction.affineMap φ) := by
  letI := targetGroup (K := K) E
  letI := targetGroup (K := K) H
  apply ComponentAffine.isMonHom_from_coordinates φ (counit (K := K) H) (delta (K := K) H)
  · exact target_unit H
  · exact target_multiplication_tensor H
  · rw [target_counit]
    exact comparison_counit E H φ e hφ
  · rw [target_comultiplication]
    exact comparison_comultiplication E H φ e hφ

omit [PerfectField k] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
  [IsAffine E.left] [IsAffine H.left] [LocallyOfFiniteType E.hom] [LocallyOfFiniteType H.hom] in
/-- Field-point lifting commutes with the whole map. -/
theorem comparison_point_lift (i : E ⟶ H)
    (p : AffineEtaleReduction.affine (A := k) K ⟶ E) :
    (ScalarFiber.pointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) H).symm (p ≫ i) =
      (ScalarFiber.pointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E).symm p ≫
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map i := by
  change ScalarFiber.pointFromBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) H (p ≫ i) =
    ScalarFiber.pointFromBase (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E p ≫
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map i
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [ScalarFiber.pointFromBase,Over.homMk_left,Over.comp_left,Category.assoc,
      Over.pullback_map_left,pullback.lift_fst]
    rw [← Category.assoc,pullback.lift_fst]
    rfl
  · simp only [ScalarFiber.pointFromBase,Over.homMk_left,Over.comp_left,Category.assoc,
      Over.pullback_map_left,pullback.lift_snd]

include hφ in
/-- Class and invariant coefficient squares imply the whole
base-field triangle. This reflects maps, not finite-field density. -/
theorem comparison_source_triangle (i : E ⟶ H)
    (hi : ∀ q : ComponentPointGroup.Points (fibre (K := K) E),
      e (ComponentPointGroup.projection (fibre E) q) =
        ComponentPointGroup.projection (fibre H)
          (q ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map i)) :
    i ≫ componentProjection (K := K) H =
      componentProjection (K := K) E ≫ AffineEtaleReduction.affineMap φ := by
  apply invariant_scheme_maps_ext (K := K) H E
  intro p
  let πE : E ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) := componentProjection E
  let πH : H ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) H) := componentProjection H
  change p ≫ (i ≫ πH) = p ≫ (πE ≫ AffineEtaleReduction.affineMap φ)
  rw [← Category.assoc, ← Category.assoc]
  apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) H)).injective
  change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) H) ((p ≫ i) ≫ πH) =
    AffineEtaleReduction.coordinates (invariantAlgebra (K := K) H) ((p ≫ πE) ≫ AffineEtaleReduction.affineMap φ)
  rw [ComponentAffine.coordinates_postcompose,
    show AffineEtaleReduction.coordinates (invariantAlgebra (K := K) H) ((p ≫ i) ≫ πH) = _ from
      componentProjection_field_coordinates H (p ≫ i),
    show AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ πE) = _ from
      componentProjection_field_coordinates E p]
  apply AlgHom.ext
  intro f
  change f.val (ComponentPointGroup.projection (fibre H) _) =
    (φ f).val (ComponentPointGroup.projection (fibre E) _)
  have hx := comparison_point_lift E H i p
  have hc := hi ((ScalarFiber.pointsMulEquiv
    (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E).symm p)
  exact (congrArg f.val ((congrArg (ComponentPointGroup.projection (fibre (K := K) H)) hx).trans
    hc.symm)).trans (hφ f _).symm

end LocalDensityMass.ComponentGalois
