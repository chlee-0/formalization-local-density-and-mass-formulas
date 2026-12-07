import LocalDensityMass.Geometry.Residual.ResidualProductOpenImageSmoothness
import LocalDensityMass.Geometry.Components.ComponentSchemes.ResidualProductComponentImage
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisComparison

/-! For surjectivity of the residual product map, supported symmetries meet every target
component. The clopen smooth image is therefore the entire target. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance faithfulSurjectivitySourceGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance faithfulSurjectivityTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance faithfulSurjectivityQuotientGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance faithfulSurjectivityPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance faithfulSurjectivityProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D

/-- Every geometric component contains an source image. -/
theorem residualProduct_geometric_components_surjective :
    let K := AlgebraicClosure κ
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    Function.Surjective (fun x : (B.obj (L.componentResidueObject D m)).left =>
      ConnectedComponents.mk ((B.map (L.residualProductMap D m hm)).left x)) := by
  intro K B c
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) K
  let G := B.obj (L.componentResidueObject D m)
  let H := B.obj (L.residualProductTarget D)
  let componentTarget := L.residualComponentObject D
  letI : GrpObj G := Functor.grpObjObj
  letI : GrpObj H := Functor.grpObjObj
  letI : GrpObj (B.obj componentTarget) := Functor.grpObjObj
  letI : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
  letI : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
  letI : LocallyOfFiniteType H.hom := (GeometricComponentModel.field_geometry (K := K) _).2
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  letI : JacobsonSpace H.left := LocallyOfFiniteType.jacobsonSpace H.hom
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints
    (connectedComponent_nonempty (x := z)) isClosed_connectedComponent.isLocallyClosed
  let p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H :=
    Over.homMk _ ((pointEquivClosedPoint H.hom).symm ⟨y,hyc⟩).2
  have hp : p.left (closedPoint K) = y := by
    change pointOfClosedPoint H.hom y hyc (closedPoint K) = y
    exact pointOfClosedPoint_apply H.hom y hyc (closedPoint K)
  let eH := ScalarFiber.pointsMulEquiv b (L.residualProductTarget D)
  let eG := ScalarFiber.pointsMulEquiv b (L.componentResidueObject D m)
  let pbase := eH p
  obtain ⟨g,hg⟩ := L.residualProduct_component_projection_points_surjective D m hm
    (pbase ≫ L.residualComponentProjection D)
  let q := eG.symm g
  have heq : q ≫ B.map (L.residualProductMap D m hm) ≫
        B.map (L.residualComponentProjection D) = p ≫ B.map (L.residualComponentProjection D) := by
    have h := congrArg
      ((ScalarFiber.pointsMulEquiv b componentTarget).symm)
      (show g ≫ L.residualProductMap D m hm ≫ L.residualComponentProjection D =
        pbase ≫ L.residualComponentProjection D from hg)
    have hphi : eH.symm (g ≫ L.residualProductMap D m hm) =
        eG.symm g ≫ B.map (L.residualProductMap D m hm) :=
      ComponentGalois.comparison_point_lift (L.componentResidueObject D m)
        (L.residualProductTarget D) (L.residualProductMap D m hm) g
    have hprojection (a : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D) :
        (ScalarFiber.pointsMulEquiv b componentTarget).symm
          (a ≫ L.residualComponentProjection D) =
        eH.symm a ≫ B.map (L.residualComponentProjection D) :=
      ComponentGalois.comparison_point_lift (L.residualProductTarget D)
        componentTarget (L.residualComponentProjection D) a
    have hleft : (ScalarFiber.pointsMulEquiv b componentTarget).symm
        (g ≫ L.residualProductMap D m hm ≫ L.residualComponentProjection D) =
        q ≫ B.map (L.residualProductMap D m hm) ≫ B.map (L.residualComponentProjection D) := by
      calc
        _ = eH.symm (g ≫ L.residualProductMap D m hm) ≫ B.map (L.residualComponentProjection D) :=
          (congrArg (ScalarFiber.pointsMulEquiv b componentTarget).symm
            (Category.assoc g (L.residualProductMap D m hm) (L.residualComponentProjection D)).symm).trans
            (hprojection (g ≫ L.residualProductMap D m hm))
        _ = _ := (congrArg
          (fun a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H =>
            a ≫ B.map (L.residualComponentProjection D)) hphi).trans (Category.assoc _ _ _)
    have hright : (ScalarFiber.pointsMulEquiv b componentTarget).symm
        (pbase ≫ L.residualComponentProjection D) = p ≫ B.map (L.residualComponentProjection D) :=
      (hprojection pbase).trans (congrArg
        (fun a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H =>
          a ≫ B.map (L.residualComponentProjection D)) (eH.symm_apply_apply p))
    exact hleft.symm.trans (h.trans hright)
  have hpoint := congrArg (fun r => r.left (closedPoint K)) heq
  have hcc := (L.residualComponentProjection_geometric_fibres D
    ((B.map (L.residualProductMap D m hm)).left (q.left (closedPoint K)))
    (p.left (closedPoint K))).mp hpoint
  refine ⟨q.left (closedPoint K), ?_⟩
  rw [hp] at hcc
  exact hcc.trans (ConnectedComponents.coe_eq_coe'.mpr hy)

/-- Same geometric phi is scheme-surjective by the author's component argument. -/
theorem residualProduct_geometric_surjective_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.residualProductMap D m hm)).left := by
  constructor
  intro y
  obtain ⟨x,hx⟩ := L.residualProduct_geometric_components_surjective D m hm (ConnectedComponents.mk y)
  exact (L.residualProduct_geometric_image_component_saturated_of_smoothness D m hm
    (AlgebraicClosure κ) Smoothness x) ((ConnectedComponents.coe_eq_coe'.mp hx.symm))

/-- Surjectivity descends to same residue field phi through its scalar square. -/
theorem residualProduct_surjective_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Surjective (L.residualProductMap D m hm).left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let φ := L.residualProductMap D m hm
  letI : Surjective b := ⟨fun x => ⟨closedPoint _,Subsingleton.elim _ _⟩⟩
  letI : Surjective ((Over.pullback b).map φ).left :=
    L.residualProduct_geometric_surjective_of_smoothness D m hm Smoothness
  letI : Surjective (pullback.fst (L.residualProductTarget D).hom b) := inferInstance
  haveI : Surjective (((Over.pullback b).map φ).left ≫
      pullback.fst (L.residualProductTarget D).hom b) := inferInstance
  haveI : Surjective (pullback.fst (L.componentResidueObject D m).hom b ≫ φ.left) := by
    have he : ((Over.pullback b).map φ).left ≫ pullback.fst (L.residualProductTarget D).hom b =
        pullback.fst (L.componentResidueObject D m).hom b ≫ φ.left := by
      exact pullback.lift_fst _ _ _
    rw [← he]
    infer_instance
  exact Surjective.of_comp (pullback.fst (L.componentResidueObject D m).hom b) φ.left

end LocalDensityMass.BasedLattice
