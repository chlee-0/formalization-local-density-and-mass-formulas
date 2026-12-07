import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModelCore

/-! Scalar maps and geometric component groups of an arbitrary
affine finite-type group. No Galois action or finite-support certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

abbrev fibre := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E
instance fibreAffine : IsAffine (fibre (K := K) E).left := (GeometricComponentModel.field_geometry E).1
instance fibreFinite : LocallyOfFiniteType (fibre (K := K) E).hom := (GeometricComponentModel.field_geometry E).2
abbrev Labels := GeometricComponentModel.Labels (fibre (K := K) E)

/-- Literal contravariant field Spec isomorphism. -/
def fieldIso (σ : K ≃ₐ[k] K) : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

omit [IsAlgClosed K] in
theorem fieldIso_base (σ : K ≃ₐ[k] K) :
    (fieldIso σ).hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := k) K =
      GroupFiberNeighborhood.scalarBaseMap (A := k) K := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes a

/-- Scalar map of the same field pullback, preserving both projections. -/
def scalarIso (σ : K ≃ₐ[k] K) : (fibre (K := K) E).left ≅ (fibre (K := K) E).left :=
  ScalarFiber.iso (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E (fieldIso σ) (fieldIso_base σ)

def pointEquiv (σ : K ≃ₐ[k] K) : ComponentPointGroup.Points (fibre (K := K) E) ≃*
    ComponentPointGroup.Points (fibre (K := K) E) :=
  ScalarFiber.pointsScalarEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E
    (fieldIso σ) (fieldIso_base σ)

/-- The class permutation comes from the schematic scalar map. -/
def componentEquiv (σ : K ≃ₐ[k] K) : Labels (K := K) E ≃ Labels (K := K) E :=
  (ComponentPointGroup.classesEquiv (fibre E)).trans
    ((schemeComponentEquiv (scalarIso E σ)).trans (ComponentPointGroup.classesEquiv (fibre E)).symm)

theorem componentEquiv_classes (σ : K ≃ₐ[k] K) (c : Labels (K := K) E) :
    ComponentPointGroup.classesEquiv (fibre E) (componentEquiv E σ c) =
      schemeComponentEquiv (scalarIso E σ) (ComponentPointGroup.classesEquiv (fibre E) c) := by
  simp only [componentEquiv,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem componentEquiv_projection (σ : K ≃ₐ[k] K) (p : ComponentPointGroup.Points (fibre E)) :
    componentEquiv E σ (ComponentPointGroup.projection (fibre E) p) =
      ComponentPointGroup.projection (fibre E) (pointEquiv E σ p) := by
  apply (ComponentPointGroup.classesEquiv (fibre E)).injective
  rw [componentEquiv_classes]
  change ConnectedComponents.mk ((scalarIso E σ).hom (p.left (IsLocalRing.closedPoint K))) =
    ConnectedComponents.mk ((pointEquiv E σ p).left (IsLocalRing.closedPoint K))
  have hp := ScalarFiber.pointsScalarEquiv_left
    (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E (fieldIso σ) (fieldIso_base σ) p
  have hz : (fieldIso σ).inv (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  have hx := congrArg (fun f : Spec (CommRingCat.of K) ⟶ (fibre (K := K) E).left =>
    f (IsLocalRing.closedPoint K)) hp
  change (pointEquiv E σ p).left (IsLocalRing.closedPoint K) =
    (scalarIso E σ).hom (p.left ((fieldIso σ).inv (IsLocalRing.closedPoint K))) at hx
  rw [hz] at hx
  exact congrArg ConnectedComponents.mk hx.symm

/-- True group automorphism of the labels. -/
def componentMulEquiv (σ : K ≃ₐ[k] K) : Labels (K := K) E ≃* Labels (K := K) E where
  toEquiv := componentEquiv E σ
  map_mul' c d := by
    refine Quotient.inductionOn₂ c d ?_
    intro p q
    change componentEquiv E σ (ComponentPointGroup.projection _ (p*q)) =
      componentEquiv E σ (ComponentPointGroup.projection _ p) * componentEquiv E σ (ComponentPointGroup.projection _ q)
    rw [componentEquiv_projection,componentEquiv_projection,componentEquiv_projection,map_mul,map_mul]

omit [IsAlgClosed K] [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] in
theorem scalarIso_one : (scalarIso (K := K) E 1).hom = 𝟙 _ := by
  dsimp only [scalarIso,ScalarFiber.iso_hom]
  apply pullback.hom_ext
  · rw [ScalarFiber.map_fst]
    exact (Category.id_comp (pullback.fst E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K))).symm
  · rw [ScalarFiber.map_snd]
    change _ ≫ Spec.map (𝟙 (CommRingCat.of K)) = _
    rw [Spec.map_id,Category.comp_id]
    exact (Category.id_comp (pullback.snd E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K))).symm

omit [IsAlgClosed K] [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom] in
theorem scalarIso_trans (σ τ : K ≃ₐ[k] K) :
    (scalarIso E (σ.trans τ)).hom = (scalarIso E τ).hom ≫ (scalarIso E σ).hom := by
  apply pullback.hom_ext
  · simp only [scalarIso,ScalarFiber.iso_hom,Category.assoc,ScalarFiber.map_fst]
  · simp only [scalarIso,ScalarFiber.iso_hom,Category.assoc,ScalarFiber.map_snd]
    rw [← Category.assoc,ScalarFiber.map_snd,Category.assoc]
    congr 1
    change Spec.map (CommRingCat.ofHom (σ.trans τ).toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp]
    rfl

theorem component_one (c : Labels (K := K) E) : componentMulEquiv E 1 c = c := by
  apply (ComponentPointGroup.classesEquiv (fibre E)).injective
  rw [show componentMulEquiv E 1 c = componentEquiv E 1 c from rfl,componentEquiv_classes]
  refine Quotient.inductionOn (ComponentPointGroup.classesEquiv (fibre E) c) ?_
  intro x
  change ConnectedComponents.mk ((scalarIso E 1).hom x) = ConnectedComponents.mk x
  rw [scalarIso_one]
  rfl

/-- Contravariance is retained, rather than silently changing the LEFT action. -/
theorem component_mul (σ τ : K ≃ₐ[k] K) (c : Labels (K := K) E) :
    componentMulEquiv E (σ*τ) c = componentMulEquiv E τ (componentMulEquiv E σ c) := by
  apply (ComponentPointGroup.classesEquiv (fibre E)).injective
  change ComponentPointGroup.classesEquiv (fibre E) (componentEquiv E (σ*τ) c) =
    ComponentPointGroup.classesEquiv (fibre E) (componentEquiv E τ (componentEquiv E σ c))
  simp only [componentEquiv_classes]
  refine Quotient.inductionOn (ComponentPointGroup.classesEquiv (fibre E) c) ?_
  intro x
  change ConnectedComponents.mk ((scalarIso E (τ.trans σ)).hom x) =
    ConnectedComponents.mk ((scalarIso E τ).hom ((scalarIso E σ).hom x))
  rw [scalarIso_trans]
  rfl

/-- The genuine LEFT representation uses the inverse scalar convention. -/
def representation : (K ≃ₐ[k] K) →* MulAut (Labels (K := K) E) where
  toFun σ := componentMulEquiv E σ⁻¹
  map_one' := by ext c; exact component_one E c
  map_mul' σ τ := by ext c; exact (by rw [mul_inv_rev,component_mul]; rfl)

/-- Entire semilinear function representation on the same labels. -/
def functionRepresentation : (K ≃ₐ[k] K) →* ((Labels (K := K) E → K) ≃ₐ[k] (Labels (K := K) E → K)) where
  toFun σ := SemilinearFunctions.scalarEquiv σ (componentMulEquiv E σ).toEquiv
  map_one' := by ext f c; exact congrArg f (component_one E c)
  map_mul' σ τ := by
    ext f c
    change σ (τ (f (componentMulEquiv E (σ*τ) c))) =
      σ (τ (f (componentMulEquiv E τ (componentMulEquiv E σ c))))
    rw [component_mul]

variable {E} {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  [IsAffine H.left] [LocallyOfFiniteType H.hom]

local instance fibreMapHom (f : E ⟶ H) [IsMonHom f] :
    IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f) :=
  Functor.map.instIsMonHom _ _ _

omit [IsAlgClosed K] [IsAffine E.left] [LocallyOfFiniteType E.hom]
  [IsAffine H.left] [LocallyOfFiniteType H.hom] in
/-- Scalar point maps commute with every group morphism. -/
theorem pointEquiv_natural (f : E ⟶ H) [IsMonHom f] (σ : K ≃ₐ[k] K)
    (p : ComponentPointGroup.Points (fibre (K := K) E)) :
    pointEquiv H σ (p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f) =
      pointEquiv E σ p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f := by
  apply Over.OverMorphism.ext
  simp only [pointEquiv, ScalarFiber.pointsScalarEquiv_left, Over.comp_left,Category.assoc]
  rw [← ScalarFiber.map_natural (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E f]

/-- Schematic class compatibility gives Galois compatibility of the
same labels. Source clients prove the class square from maps. -/
theorem component_equiv_natural (f : E ⟶ H) (e : Labels (K := K) E ≃ Labels (K := K) H)
    (he : ∀ c, ComponentPointGroup.classesEquiv (fibre H) (e c) =
      schemeComponentMap ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left
        (ComponentPointGroup.classesEquiv (fibre E) c))
    (σ : K ≃ₐ[k] K) (c : Labels (K := K) E) :
    e (componentMulEquiv E σ c) = componentMulEquiv H σ (e c) := by
  apply (ComponentPointGroup.classesEquiv (fibre H)).injective
  change ComponentPointGroup.classesEquiv (fibre H) (e (componentEquiv E σ c)) =
    ComponentPointGroup.classesEquiv (fibre H) (componentEquiv H σ (e c))
  rw [he,componentEquiv_classes,componentEquiv_classes,he]
  exact schemeComponentEquiv_natural
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left
    (scalarIso E σ) (scalarIso H σ)
    (ScalarFiber.map_natural (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E f
      (fieldIso σ) (fieldIso_base σ)) _

end LocalDensityMass.ComponentGalois
