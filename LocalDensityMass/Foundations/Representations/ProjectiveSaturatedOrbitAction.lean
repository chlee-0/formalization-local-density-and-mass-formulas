import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedTranslations
import LocalDensityMass.Foundations.FlatDescent.ProjectiveScalarGeometry
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! Whole regular restriction of the same saturated cone action to its locally closed image. No flatness or quotient premise is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.SmoothAffineProduct
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- An affine smooth source is geometrically reduced over its field. -/
theorem geometricallyReduced (G : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine G.left] [Smooth G.hom] : GeometricallyReduced G.hom := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsReduced) (f := G.hom)).mpr
  intro K _ y
  let M : Over (NaiveOrthogonal.Base (A := K)) := Over.mk (pullback.snd G.hom y)
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  letI : IsAffine M.left := inferInstanceAs (IsAffine (pullback G.hom y))
  letI : Smooth M.hom := inferInstanceAs (Smooth (pullback.snd G.hom y))
  exact AffineReducedField.smooth_reduced M

/-- Reducedness of the product with any reduced finite-type target. -/
theorem reduced (G O : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine G.left] [Smooth G.hom] [IsReduced O.left]
    [LocallyOfFiniteType O.hom] : IsReduced (G ⊗ O).left := by
  letI := geometricallyReduced G
  letI : IsLocallyNoetherian O.left := @LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (.of k)) O.hom inferInstance inferInstance
  change IsReduced (pullback G.hom O.hom)
  infer_instance
end LocalDensityMass.SmoothAffineProduct

namespace LocalDensityMass.ClosedPointContainment
/-- Constructible inverse-image complements detect all points. -/
theorem range_subset {X Y : Scheme.{u}} [JacobsonSpace X]
    (f : X ⟶ Y) (s : Set Y) (hs : IsConstructible s)
    (hc : ∀ x, IsClosed ({x} : Set X) → f x ∈ s) : Set.range f ⊆ s := by
  rintro y ⟨x,rfl⟩
  by_contra hx
  obtain ⟨z,hz,hzc⟩ := ConstructibleImage.exists_closed (f ⁻¹' s)ᶜ
    (f.isConstructible_preimage hs).compl ⟨x,hx⟩
  exact hz (hc z hzc)
end LocalDensityMass.ClosedPointContainment

namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V]
  (b : Module.Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [Smooth E.hom] (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance saturatedActionGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local notation "G" => Unitriangular.glObject k 1 ⊗ E
local notation "C" => symmetricCone (k := k) (V := V)
/-- Reducible spelling of the same closure over its base. -/
abbrev saturatedActionClosure : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (Y := ReducedOrbitClosure.object (saturatedConeOrbit b E r v).left)
    (ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left ≫ (C).hom)
local notation "Z" => saturatedActionClosure b E r v
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))
local instance actionGReduced : IsReduced (Unitriangular.glObject k 1 ⊗ E).left := saturatedSource_reduced E
local instance actionGAffine : IsAffine (Unitriangular.glObject k 1 ⊗ E).left := (saturatedSource_geometry E).1
local instance actionGSmooth : Smooth (Unitriangular.glObject k 1 ⊗ E).hom := saturatedSource_smooth E
local instance actionGFT : LocallyOfFiniteType (Unitriangular.glObject k 1 ⊗ E).hom := (saturatedSource_geometry E).2
local instance actionCAffine : IsAffine (symmetricCone (k := k) (V := V)).left := by
  change IsAffine (Spec (.of (SymmetricAlgebra k (Module.Dual k V))))
  infer_instance
local instance actionZReduced : IsReduced (saturatedActionClosure b E r v).left := ReducedOrbitClosure.object_reduced _
local instance actionZFT : LocallyOfFiniteType (saturatedActionClosure b E r v).hom := by
  letI : LocallyOfFiniteType (symmetricCone (k := k) (V := V)).hom := symmetricCone_finiteType b
  change LocallyOfFiniteType (ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left ≫ (C).hom)
  infer_instance

variable (U : (ReducedOrbitClosure.object (saturatedConeOrbit b E r v).left).Opens)
local notation "O" => OpenFactor.object (Y := Z) U

/-- Open-then-closed inclusion in the same cone. -/
def saturatedOrbitInclusion : O ⟶ C := Over.homMk
  (U.ι ≫ ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left) rfl

instance saturatedOrbitInclusion_mono : Mono (saturatedOrbitInclusion b E r v U) := by
  letI : Mono (saturatedOrbitInclusion b E r v U).left := by
    change Mono (U.ι ≫ ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left)
    letI : Mono (ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left) := by
      change Mono (ReducedOrbitClosure.ideal (saturatedConeOrbit b E r v).left).subschemeι
      infer_instance
    exact mono_comp _ _
  constructor
  intro X f g h
  apply Over.OverMorphism.ext
  exact (cancel_mono (saturatedOrbitInclusion b E r v U).left).mp (congrArg (fun t => t.left) h)

/-- The ambient regular morphism on the product with the open. -/
def saturatedOrbitAmbientAction : G ⊗ O ⟶ C :=
  lift (fst _ _) (snd _ _ ≫ saturatedOrbitInclusion b E r v U) ≫ saturatedConeAction b E r

/-- Same entire old action, on every receiving scheme over k. -/
theorem saturatedOrbitAmbientAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (q : X ⟶ O) :
    lift g q ≫ saturatedOrbitAmbientAction b E r v U =
      lift g (q ≫ saturatedOrbitInclusion b E r v U) ≫ saturatedConeAction b E r := by
  rw [saturatedOrbitAmbientAction,← Category.assoc,comp_lift]
  simp only [lift_fst,Category.assoc,lift_snd_assoc]

/-- The whole saturated orbit intertwines genuine product-group multiplication. -/
theorem saturatedConeOrbit_multiply {X : Over (NaiveOrthogonal.Base (A := k))}
    (g h : X ⟶ G) :
    (g*h) ≫ saturatedConeOrbit b E r v =
      lift g (h ≫ saturatedConeOrbit b E r v) ≫ saturatedConeAction b E r := by
  rw [saturatedConeOrbit_evaluate,saturatedConeAction_associative]
  rw [← saturatedConeOrbit_evaluate]

/-- Product geometry is derived, not a reducedness certificate. -/
theorem saturatedOrbitAction_source_geometry :
    IsReduced (G ⊗ O).left ∧ LocallyOfFiniteType (G ⊗ O).hom := by
  letI : IsReduced (OpenFactor.object (Y := Z) U).left := isReduced_of_isOpenImmersion U.ι
  letI : LocallyOfFiniteType (OpenFactor.object (Y := Z) U).hom := by
    change LocallyOfFiniteType (U.ι ≫ (Z).hom)
    infer_instance
  refine ⟨SmoothAffineProduct.reduced G O,?_⟩
  change LocallyOfFiniteType (pullback.fst _ _ ≫ (G).hom)
  infer_instance


variable (hU : (U : Set (ReducedOrbitClosure.object (saturatedConeOrbit b E r v).left)) =
  Set.range (ReducedOrbitClosure.factor (saturatedConeOrbit b E r v).left))

include hU in
/-- Range identity, retaining the old cone orbit. -/
theorem saturatedOrbitInclusion_range :
    Set.range (saturatedOrbitInclusion b E r v U).left =
      Set.range (saturatedConeOrbit b E r v).left := by
  change Set.range (ReducedOrbitClosure.inclusion _ ∘ U.ι) = _
  rw [Set.range_comp,Scheme.Opens.range_ι,hU,← Set.range_comp]
  change Set.range (ReducedOrbitClosure.factor (saturatedConeOrbit b E r v).left ≫
    ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left) = _
  rw [ReducedOrbitClosure.factor_inclusion]

include hU in
/-- Closed-field point lifts and a constructible complement reach ALL product points. -/
theorem saturatedOrbitAmbientAction_range :
    Set.range (saturatedOrbitAmbientAction b E r v U).left ⊆
      Set.range (saturatedConeOrbit b E r v).left := by
  letI := (saturatedOrbitAction_source_geometry b E r v U).2
  letI : JacobsonSpace (G ⊗ O).left := @LocallyOfFiniteType.jacobsonSpace _
    (Spec (.of k)) (G ⊗ O).hom inferInstance inferInstance
  apply ClosedPointContainment.range_subset _ _ (saturatedConeOrbit_constructible b E r v)
  intro x hxc
  let p : P ⟶ G ⊗ O := GroupFlatOpen.point (H := G ⊗ O) x hxc
  let q : P ⟶ O := p ≫ snd _ _
  have hq : (q ≫ saturatedOrbitInclusion b E r v U).left (IsLocalRing.closedPoint k) ∈
      Set.range (saturatedConeOrbit b E r v).left := by
    rw [← saturatedOrbitInclusion_range b E r v U hU]
    exact ⟨q.left (IsLocalRing.closedPoint k),rfl⟩
  obtain ⟨h,hh⟩ := ConstructibleOrbitOpen.point_lift (saturatedConeOrbit b E r v)
    (q ≫ saturatedOrbitInclusion b E r v U) hq
  have he : p ≫ saturatedOrbitAmbientAction b E r v U =
      ((p ≫ fst _ _) * h) ≫ saturatedConeOrbit b E r v := by
    rw [saturatedOrbitAmbientAction,← Category.assoc,comp_lift]
    change lift (p ≫ fst _ _) (q ≫ saturatedOrbitInclusion b E r v U) ≫ _ = _
    rw [← hh,← saturatedConeOrbit_multiply]
  have hv := congrArg (fun t => t.left (IsLocalRing.closedPoint k)) he
  change (saturatedOrbitAmbientAction b E r v U).left
    (p.left (IsLocalRing.closedPoint k)) = _ at hv
  rw [GroupFlatOpen.point_value (K := k) (H := G ⊗ O) x hxc] at hv
  exact ⟨((p ≫ fst _ _) * h).left (IsLocalRing.closedPoint k),hv.symm⟩

/-- The old ambient joint morphism factors whole through the same reduced closure. -/
def saturatedOrbitActionToClosure : G ⊗ O ⟶ Z := by
  letI := (saturatedOrbitAction_source_geometry b E r v U).1
  let a := (saturatedOrbitAmbientAction b E r v U).left
  let I := ReducedOrbitClosure.ideal (saturatedConeOrbit b E r v).left
  have hc : Set.range a ⊆ (I.support : Set (C).left) := by
    change Set.range a ⊆ closure (Set.range (saturatedConeOrbit b E r v).left)
    exact (saturatedOrbitAmbientAction_range b E r v U hU).trans subset_closure
  let q := ReducedOrbitClosure.lift a I hc
  exact Over.homMk q (by
    change q ≫ (I.subschemeι ≫ (C).hom) = _
    rw [← Category.assoc,ReducedOrbitClosure.lift_ι]
    exact (saturatedOrbitAmbientAction b E r v U).w)

theorem saturatedOrbitActionToClosure_inclusion :
    (saturatedOrbitActionToClosure b E r v U hU).left ≫
      ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left =
        (saturatedOrbitAmbientAction b E r v U).left := by
  letI := (saturatedOrbitAction_source_geometry b E r v U).1
  have hc : Set.range (saturatedOrbitAmbientAction b E r v U).left ⊆
      ((ReducedOrbitClosure.ideal (saturatedConeOrbit b E r v).left).support : Set (C).left) := by
    change Set.range _ ⊆ closure (Set.range (saturatedConeOrbit b E r v).left)
    exact (saturatedOrbitAmbientAction_range b E r v U hU).trans subset_closure
  exact ReducedOrbitClosure.lift_ι (saturatedOrbitAmbientAction b E r v U).left
    (ReducedOrbitClosure.ideal (saturatedConeOrbit b E r v).left) hc

include hU in
theorem saturatedOrbitActionToClosure_range :
    Set.range (saturatedOrbitActionToClosure b E r v U hU).left ⊆ (U : Set (ReducedOrbitClosure.object (saturatedConeOrbit b E r v).left)) := by
  rintro x ⟨y,rfl⟩
  rw [hU]
  obtain ⟨p,hp⟩ := saturatedOrbitAmbientAction_range b E r v U hU ⟨y,rfl⟩
  refine ⟨p,?_⟩
  apply (ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left).isClosedEmbedding.injective
  exact (congrArg (fun t => t p) (ReducedOrbitClosure.factor_inclusion (saturatedConeOrbit b E r v).left)).trans
    (hp.trans (congrArg (fun t => t y) (saturatedOrbitActionToClosure_inclusion b E r v U hU)).symm)

/-- The regular joint action. No factor or stability certificate is supplied. -/
def saturatedOrbitAction : G ⊗ O ⟶ O :=
  OpenFactor.lift (saturatedOrbitActionToClosure b E r v U hU) U
    (saturatedOrbitActionToClosure_range b E r v U hU)

/-- Whole action restriction through the old cone inclusion. -/
theorem saturatedOrbitAction_inclusion :
    saturatedOrbitAction b E r v U hU ≫ saturatedOrbitInclusion b E r v U =
      saturatedOrbitAmbientAction b E r v U := by
  apply Over.OverMorphism.ext
  change (saturatedOrbitAction b E r v U hU).left ≫ (U.ι ≫ _) = _
  rw [← Category.assoc]
  have he := congrArg (fun t => t.left) (OpenFactor.lift_inclusion
    (saturatedOrbitActionToClosure b E r v U hU) U
      (saturatedOrbitActionToClosure_range b E r v U hU))
  change (saturatedOrbitAction b E r v U hU).left ≫ U.ι = _ at he
  rw [he,saturatedOrbitActionToClosure_inclusion]

/-- Arbitrary scheme tests retain the entire old regular ambient action. -/
theorem saturatedOrbitAction_on_scheme_tests {T : Scheme.{u}}
    (p : T ⟶ (G ⊗ O).left) :
    (p ≫ (saturatedOrbitAction b E r v U hU).left) ≫
      (saturatedOrbitInclusion b E r v U).left =
        p ≫ (saturatedOrbitAmbientAction b E r v U).left := by
  rw [Category.assoc]
  exact congrArg (fun t => p ≫ t.left) (saturatedOrbitAction_inclusion b E r v U hU)

theorem saturatedOrbitAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (q : X ⟶ O) :
    (lift g q ≫ saturatedOrbitAction b E r v U hU) ≫ saturatedOrbitInclusion b E r v U =
      lift g (q ≫ saturatedOrbitInclusion b E r v U) ≫ saturatedConeAction b E r := by
  rw [Category.assoc,saturatedOrbitAction_inclusion,saturatedOrbitAmbientAction_on_tests]

theorem saturatedOrbitAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ O) : lift (1 : X ⟶ G) q ≫ saturatedOrbitAction b E r v U hU = q := by
  apply (cancel_mono (saturatedOrbitInclusion b E r v U)).mp
  rw [saturatedOrbitAction_on_tests,saturatedConeAction_one]

theorem saturatedOrbitAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (g h : X ⟶ G) (q : X ⟶ O) :
    lift (g*h) q ≫ saturatedOrbitAction b E r v U hU =
      lift g (lift h q ≫ saturatedOrbitAction b E r v U hU) ≫ saturatedOrbitAction b E r v U hU := by
  apply (cancel_mono (saturatedOrbitInclusion b E r v U)).mp
  rw [saturatedOrbitAction_on_tests,saturatedOrbitAction_on_tests,saturatedOrbitAction_on_tests,
    saturatedConeAction_associative]

theorem saturatedOrbitAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (q : X ⟶ O) :
    lift g (lift g⁻¹ q ≫ saturatedOrbitAction b E r v U hU) ≫ saturatedOrbitAction b E r v U hU = q ∧
    lift g⁻¹ (lift g q ≫ saturatedOrbitAction b E r v U hU) ≫ saturatedOrbitAction b E r v U hU = q := by
  constructor
  · rw [← saturatedOrbitAction_associative,mul_inv_cancel,saturatedOrbitAction_one]
  · rw [← saturatedOrbitAction_associative,inv_mul_cancel,saturatedOrbitAction_one]

theorem saturatedOrbitAction_unitor :
    ((η[G]) ▷ O) ≫ saturatedOrbitAction b E r v U hU = (λ_ O).hom :=
  cartesianAction_unit_diagram _ _ _ (saturatedOrbitAction_one b E r v U hU (𝟙 O))

theorem saturatedOrbitAction_associator :
    (μ[G] ▷ O) ≫ saturatedOrbitAction b E r v U hU =
      (α_ G G O).hom ≫ (G ◁ saturatedOrbitAction b E r v U hU) ≫ saturatedOrbitAction b E r v U hU :=
  cartesianAction_associator_diagram _ _ _ (fun _ => saturatedOrbitAction_associative b E r v U hU)


/-- Equivariance retains a GIVEN whole orbit map and its cone triangle. -/
theorem saturatedOrbitAction_equivariant (p : G ⟶ O)
    (hp : p ≫ saturatedOrbitInclusion b E r v U = saturatedConeOrbit b E r v)
    {X : Over (NaiveOrthogonal.Base (A := k))} (g h : X ⟶ G) :
    lift g (h ≫ p) ≫ saturatedOrbitAction b E r v U hU = (g*h) ≫ p := by
  apply (cancel_mono (saturatedOrbitInclusion b E r v U)).mp
  rw [saturatedOrbitAction_on_tests,Category.assoc,hp,← saturatedConeOrbit_multiply,
    Category.assoc,hp]

/-- Whole equivariance on the universal product, with the genuine group multiplication. -/
theorem saturatedOrbitAction_equivariant_square (p : G ⟶ O)
    (hp : p ≫ saturatedOrbitInclusion b E r v U = saturatedConeOrbit b E r v) :
    lift (fst G G) (snd G G ≫ p) ≫ saturatedOrbitAction b E r v U hU = μ[G] ≫ p := by
  simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp] using
    saturatedOrbitAction_equivariant b E r v U hU p hp (fst G G) (snd G G)

def saturatedOrbitTranslation (g : P ⟶ G) : O ⟶ O :=
  lift (toUnit O ≫ g) (𝟙 O) ≫ saturatedOrbitAction b E r v U hU

theorem saturatedOrbitTranslation_on_tests (g : P ⟶ G)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ O) :
    q ≫ saturatedOrbitTranslation b E r v U hU g =
      lift (toUnit X ≫ g) q ≫ saturatedOrbitAction b E r v U hU := by
  rw [saturatedOrbitTranslation,← Category.assoc,comp_lift]
  simp only [Category.comp_id,comp_toUnit_assoc]

theorem saturatedOrbitTranslation_one : saturatedOrbitTranslation b E r v U hU 1 = 𝟙 O := by
  rw [saturatedOrbitTranslation,MonObj.comp_one,saturatedOrbitAction_one]

theorem saturatedOrbitTranslation_comp (g h : P ⟶ G) :
    saturatedOrbitTranslation b E r v U hU g ≫ saturatedOrbitTranslation b E r v U hU h =
      saturatedOrbitTranslation b E r v U hU (h*g) := by
  rw [saturatedOrbitTranslation_on_tests,saturatedOrbitTranslation,
    ← saturatedOrbitAction_associative,← MonObj.comp_mul]
  rfl

/-- Both inverse fields are regular maps on the same orbit. -/
def saturatedOrbitTranslationIso (g : P ⟶ G) : O ≅ O where
  hom := saturatedOrbitTranslation b E r v U hU g
  inv := saturatedOrbitTranslation b E r v U hU g⁻¹
  hom_inv_id := by rw [saturatedOrbitTranslation_comp,inv_mul_cancel,saturatedOrbitTranslation_one]
  inv_hom_id := by rw [saturatedOrbitTranslation_comp,mul_inv_cancel,saturatedOrbitTranslation_one]

theorem saturatedOrbitTranslation_inclusion (g : P ⟶ G) :
    (saturatedOrbitTranslationIso b E r v U hU g).hom ≫ saturatedOrbitInclusion b E r v U =
      saturatedOrbitInclusion b E r v U ≫ (saturatedConeTranslationIso b E r g).hom := by
  change (lift (toUnit O ≫ g) (𝟙 O) ≫ saturatedOrbitAction b E r v U hU) ≫ _ =
    saturatedOrbitInclusion b E r v U ≫ saturatedConeTranslation b E r g
  rw [saturatedOrbitAction_on_tests,saturatedConeTranslation_on_tests]
  simp only [Category.id_comp,comp_toUnit_assoc]

/-- Both inverse inclusion squares, on the same orbit. -/
theorem saturatedOrbitTranslation_inclusions (g : P ⟶ G) :
    (saturatedOrbitTranslationIso b E r v U hU g).hom ≫ saturatedOrbitInclusion b E r v U =
      saturatedOrbitInclusion b E r v U ≫ (saturatedConeTranslationIso b E r g).hom ∧
    (saturatedOrbitTranslationIso b E r v U hU g).inv ≫ saturatedOrbitInclusion b E r v U =
      saturatedOrbitInclusion b E r v U ≫ (saturatedConeTranslationIso b E r g).inv :=
  ⟨saturatedOrbitTranslation_inclusion b E r v U hU g,
    saturatedOrbitTranslation_inclusion b E r v U hU g⁻¹⟩

include hU in
/-- Rational points of the nonaffine orbit lift by the OLD affine cone map. -/
theorem saturatedOrbit_point_lift (p : G ⟶ O)
    (hp : p ≫ saturatedOrbitInclusion b E r v U = saturatedConeOrbit b E r v)
    (q : P ⟶ O) : ∃ g : P ⟶ G, g ≫ p = q := by
  have hq : (q ≫ saturatedOrbitInclusion b E r v U).left (IsLocalRing.closedPoint k) ∈
      Set.range (saturatedConeOrbit b E r v).left := by
    rw [← saturatedOrbitInclusion_range b E r v U hU]
    exact ⟨q.left (IsLocalRing.closedPoint k),rfl⟩
  obtain ⟨g,hg⟩ := ConstructibleOrbitOpen.point_lift (saturatedConeOrbit b E r v) _ hq
  refine ⟨g,(cancel_mono (saturatedOrbitInclusion b E r v U)).mp ?_⟩
  rw [Category.assoc,hp]
  exact hg

/-- Rational transitivity of the orbit, derived from whole lifts. -/
theorem saturatedOrbit_points_transitive (p : G ⟶ O)
    (hp : p ≫ saturatedOrbitInclusion b E r v U = saturatedConeOrbit b E r v)
    (x y : P ⟶ O) :
    ∃ g : P ⟶ G, x ≫ (saturatedOrbitTranslationIso b E r v U hU g).hom = y := by
  obtain ⟨a,rfl⟩ := saturatedOrbit_point_lift b E r v U hU p hp x
  obtain ⟨c,rfl⟩ := saturatedOrbit_point_lift b E r v U hU p hp y
  refine ⟨c*a⁻¹,?_⟩
  change (a ≫ p) ≫ saturatedOrbitTranslation b E r v U hU (c*a⁻¹) = _
  rw [saturatedOrbitTranslation_on_tests,toUnit_unit,Category.id_comp,
    saturatedOrbitAction_equivariant,inv_mul_cancel_right]
  exact hp

variable (hv : PrimitiveProjective.Primitive v)

include hU hv in
theorem saturatedOrbitInclusion_punctured_range :
    Set.range (saturatedOrbitInclusion b E r v U).left ⊆ Set.range (puncturedConeInclusion b).left := by
  rw [saturatedOrbitInclusion_range b E r v U hU]
  rintro x ⟨g,rfl⟩
  exact ⟨(saturatedPuncturedOrbit b E r v hv).left g,
    congrArg (fun t => t.left g) (saturatedPuncturedOrbit_triangle b E r v hv)⟩

/-- The orbit lies in the same old punctured cone, with the whole inclusion. -/
def saturatedOrbitToPunctured : O ⟶ puncturedCone b := by
  letI := puncturedConeInclusion_isOpenImmersion b
  let q := IsOpenImmersion.lift (puncturedConeInclusion b).left
    (saturatedOrbitInclusion b E r v U).left (saturatedOrbitInclusion_punctured_range b E r v U hU hv)
  have hq : q ≫ (puncturedConeInclusion b).left = (saturatedOrbitInclusion b E r v U).left :=
    IsOpenImmersion.lift_fac _ _ _
  exact Over.homMk q (by
    change q ≫ ((puncturedConeInclusion b).left ≫ (C).hom) = _
    rw [← Category.assoc,hq]
    exact (saturatedOrbitInclusion b E r v U).w)

theorem saturatedOrbitToPunctured_inclusion :
    saturatedOrbitToPunctured b E r v U hU hv ≫ puncturedConeInclusion b =
      saturatedOrbitInclusion b E r v U := by
  letI := puncturedConeInclusion_isOpenImmersion b
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

end LocalDensityMass.RepresentationProjectiveCharts
