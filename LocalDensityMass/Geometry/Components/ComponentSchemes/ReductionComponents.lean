import LocalDensityMass.Geometry.Kernel.SchemeKernel.ScalarFiberKernelNaturality
import LocalDensityMass.Geometry.Components.ComponentSchemes.ClopenComponentEquivalenceCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupFunctoriality

/-! Nilradical reduction preserves the entire underlying space, also
on every scheme base change. Component group compatibility is through the
inclusion, never an identification of unrelated kernels. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGroupReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [GrpObj E]

omit [Fintype k] [GrpObj E] in
/-- Same nilradical inclusion gives the component equivalence. -/
def components : ConnectedComponents (object E).left ≃ ConnectedComponents E.left :=
  ClopenComponents.homeoEquivalence (inclusionHomeo E)

omit [Fintype k] [GrpObj E] in
theorem components_mk (x : (object E).left) :
    components E (ConnectedComponents.mk x) = ConnectedComponents.mk ((inclusion E).left x) := rfl

omit [Fintype k] [GrpObj E] in
/-- Every scheme base change preserves the whole underlying inclusion
homeomorphism, with no field/reducedness/finite-type premise on its base. -/
def baseChangeHomeo {T : Scheme.{u}} (d : T ⟶ NaiveOrthogonal.Base (A := k)) :
    ((Over.pullback d).obj (object E)).left ≃ₜ ((Over.pullback d).obj E).left := by
  let f := (Over.pullback d).map (inclusion E)
  letI : IsClosedImmersion f.left :=
    MorphismProperty.overPullbackMap _ _ (inclusion_closed E)
  letI : Surjective f.left :=
    MorphismProperty.overPullbackMap _ _ (inclusion_surjective E)
  exact f.left.isEmbedding.toHomeomorphOfSurjective f.left.surjective

omit [Fintype k] [GrpObj E] in
theorem baseChangeHomeo_apply {T : Scheme.{u}} (d : T ⟶ NaiveOrthogonal.Base (A := k))
    (x : ((Over.pullback d).obj (object E)).left) :
    baseChangeHomeo E d x = ((Over.pullback d).map (inclusion E)).left x := rfl

omit [Fintype k] [GrpObj E] in
def baseChangeComponents {T : Scheme.{u}} (d : T ⟶ NaiveOrthogonal.Base (A := k)) :
    ConnectedComponents ((Over.pullback d).obj (object E)).left ≃
      ConnectedComponents ((Over.pullback d).obj E).left :=
  ClopenComponents.homeoEquivalence (baseChangeHomeo E d)

omit [Fintype k] [GrpObj E] in
theorem baseChangeComponents_mk {T : Scheme.{u}} (d : T ⟶ NaiveOrthogonal.Base (A := k))
    (x : ((Over.pullback d).obj (object E)).left) :
    baseChangeComponents E d (ConnectedComponents.mk x) =
      ConnectedComponents.mk (((Over.pullback d).map (inclusion E)).left x) := rfl

end LocalDensityMass.AffineGroupReduction

namespace LocalDensityMass.ComponentPointGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

/-- An inclusion homeomorphism reflects field-point component
classes; point-bijection is not substituted for this topological premise. -/
theorem map_injective_of_homeo (e : G.left ≃ₜ H.left)
    (he : ∀ x, e x = f.left x) : Function.Injective (map f) := by
  intro c d h
  refine Quotient.inductionOn₂ c d (fun p q hpq => ?_) h
  apply (projection_eq_iff G p q).mpr
  apply (ClopenComponents.homeoEquivalence e).injective
  have hc := (projection_eq_iff H (p ≫ f) (q ≫ f)).mp hpq
  change ConnectedComponents.mk (e (p.left (IsLocalRing.closedPoint k))) =
    ConnectedComponents.mk (e (q.left (IsLocalRing.closedPoint k)))
  change ConnectedComponents.mk (f.left (p.left (IsLocalRing.closedPoint k))) =
    ConnectedComponents.mk (f.left (q.left (IsLocalRing.closedPoint k))) at hc
  simpa only [he] using hc

/-- Surjectivity on field points gives surjectivity on their quotient
classes; algebraic closedness is not required for this statement. -/
theorem map_surjective_of_points (hs : Function.Surjective (pointsMap f)) :
    Function.Surjective (map f) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro q
  obtain ⟨p,hp⟩ := hs q
  exact ⟨projection G p,congrArg (projection H) hp⟩

/-- Component group equivalence uses both topological
reflection and point surjectivity, retaining the map. -/
def homeoMulEquiv (e : G.left ≃ₜ H.left) (he : ∀ x, e x = f.left x)
    (hs : Function.Surjective (pointsMap f)) : Group G ≃* Group H :=
  MulEquiv.ofBijective (map f)
    ⟨map_injective_of_homeo f e he,map_surjective_of_points f hs⟩

theorem homeoMulEquiv_projection (e : G.left ≃ₜ H.left) (he : ∀ x, e x = f.left x)
    (hs : Function.Surjective (pointsMap f)) (p : Points G) :
    homeoMulEquiv f e he hs (projection G p) = projection H (p ≫ f) := rfl

end LocalDensityMass.ComponentPointGroup



namespace LocalDensityMass.AffineGroupReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [GrpObj E]
local instance reducedGroup : GrpObj (object E) := groupObject E
local instance reductionHom : IsMonHom (inclusion E) := inclusion_isMonHom E
variable {T : Scheme.{u}} (d : T ⟶ NaiveOrthogonal.Base (A := k))

/-- Reduction inclusion on the true scalar fibre, retaining its group law. -/
theorem baseChange_isMonHom : IsMonHom ((Over.pullback d).map (inclusion E)) :=
  Functor.map.instIsMonHom _ _ _

local instance baseChangeHom : IsMonHom ((Over.pullback d).map (inclusion E)) :=
  baseChange_isMonHom E d

/-- Inclusion hom on every scalar test. -/
def baseChangePointHom (X : Over T) :
    (X ⟶ (Over.pullback d).obj (object E)) →* (X ⟶ (Over.pullback d).obj E) where
  toFun p := p ≫ (Over.pullback d).map (inclusion E)
  map_one' := MonObj.one_comp _
  map_mul' p q := MonObj.mul_comp p q _

/-- Reduced-Gamma tests factor uniquely through same reduction even after
arbitrary scheme base change. No affine/field premise on the test or base. -/
theorem baseChangePointHom_bijective (X : Over T)
    [_root_.IsReduced (NaiveOrthogonal.globalRing (Over.mk (X.hom ≫ d)))] :
    Function.Bijective (baseChangePointHom E d X) := by
  let α := ScalarFiber.testPointsMulEquiv d (object E) X
  let β := ScalarFiber.testPointsMulEquiv d E X
  let γ := pointsMulEquiv E (Over.mk (X.hom ≫ d))
  have hs (p : X ⟶ (Over.pullback d).obj (object E)) :
      β (baseChangePointHom E d X p) = γ (α p) :=
    ScalarFiber.testPointToBase_postcomp d (inclusion E) X p
  constructor
  · intro p q hpq
    apply α.injective
    apply γ.injective
    rw [← hs,← hs,hpq]
  · intro q
    obtain ⟨p,hp⟩ := α.surjective (γ.symm (β q))
    refine ⟨p,β.injective ?_⟩
    rw [hs,hp,γ.apply_symm_apply]

/-- Scalar-test group equivalence preserves the inclusion. -/
def baseChangePointsMulEquiv (X : Over T)
    [_root_.IsReduced (NaiveOrthogonal.globalRing (Over.mk (X.hom ≫ d)))] :
    (X ⟶ (Over.pullback d).obj (object E)) ≃* (X ⟶ (Over.pullback d).obj E) :=
  MulEquiv.ofBijective (baseChangePointHom E d X) (baseChangePointHom_bijective E d X)

theorem baseChangePointsMulEquiv_apply (X : Over T)
    [_root_.IsReduced (NaiveOrthogonal.globalRing (Over.mk (X.hom ≫ d)))]
    (p : X ⟶ (Over.pullback d).obj (object E)) :
    baseChangePointsMulEquiv E d X p = p ≫ (Over.pullback d).map (inclusion E) := rfl

variable (K : Type u) [Field K] [Algebra k K]

/-- Field-point component group equivalence on the true fibre,
for every receiving field. Over algebraically closed fields these are all
geometric components. No component-equivalence certificate is supplied. -/
def fieldComponentsMulEquiv :
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj (object E)) ≃*
      ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E) := by
  let d := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  let f := (Over.pullback d).map (inclusion E)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing
      (Over.mk ((𝟙_ (Over (Spec (.of K)))).hom ≫ d))) := by
    dsimp [NaiveOrthogonal.globalRing]
    infer_instance
  exact ComponentPointGroup.homeoMulEquiv f (baseChangeHomeo E d)
    (baseChangeHomeo_apply E d) (baseChangePointHom_bijective E d (𝟙_ _)).2

theorem fieldComponentsMulEquiv_projection
    (p : ComponentPointGroup.Points
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj (object E))) :
    fieldComponentsMulEquiv E K (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (p ≫
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map (inclusion E)) := rfl

end LocalDensityMass.AffineGroupReduction
