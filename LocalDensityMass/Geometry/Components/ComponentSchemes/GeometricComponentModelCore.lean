import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupProductGeometry
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentPointGroup
import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionPointLabelsCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteComponentIdempotents
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Split geometric component schemes constructed from the component
congruence of an affine finite-type group. The coordinate ring may be nonreduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits
open TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GeometricComponentModel
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Geometric points detect whole maps to finite split schemes, even from
nonreduced affine finite-type sources. -/
theorem split_scheme_maps_ext
    (X : Over (NaiveOrthogonal.Base (A := K))) [IsAffine X.left]
    [LocallyOfFiniteType X.hom] {C : Type u} [Fintype C] [DecidableEq C]
    (f g : X ⟶ AffineEtaleReduction.affine (A := K) (C → K))
    (h : ∀ p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ X, p ≫ f = p ≫ g) : f = g := by
  let R := NaiveOrthogonal.globalRing X
  letI : Algebra.FiniteType K R := ComponentAffine.globalFiniteType X
  let e := ComponentAffine.globalIso X
  apply (cancel_epi e.inv).mp
  apply (AffineEtaleReduction.coordinatesEquiv (A := K) (R := C → K) (T := R)).injective
  apply ComponentGeometricPoint.split_maps_ext
  intro φ
  have hh := h ((ComponentAffine.sameFieldTestIso (k := K)).inv ≫
    AffineEtaleReduction.affineMap φ ≫ e.inv)
  have hh' := congrArg (fun z => (ComponentAffine.sameFieldTestIso (k := K)).hom ≫ z) hh
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hh'
  have hc := congrArg (AffineEtaleReduction.coordinates (C → K)) hh'
  change φ.comp (AffineEtaleReduction.coordinates (C → K) (e.inv ≫ f)) =
    φ.comp (AffineEtaleReduction.coordinates (C → K) (e.inv ≫ g))
  simpa only [Category.assoc, AffineEtaleReduction.coordinates_comp,
    AffineEtaleReduction.coordinates_affineMap] using hc

variable (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

omit [IsAlgClosed K] [GrpObj E] in
/-- Noetherianity is derived from the full coordinate algebra. -/
theorem noetherian : NoetherianSpace E.left := by
  letI : Algebra.FiniteType K (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing E) := Algebra.FiniteType.isNoetherianRing K _
  letI : NoetherianSpace (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing E)).left :=
    inferInstanceAs (NoetherianSpace (PrimeSpectrum (NaiveOrthogonal.globalRing E)))
  exact (ComponentAffine.globalIso E).hom.left.homeomorph.isInducing.noetherianSpace

abbrev Labels := ComponentPointGroup.Group E
instance componentsFinite : Finite (ConnectedComponents E.left) := by
  letI := noetherian E
  exact scheme_connectedComponents_finite E.left
instance labelsFinite : Finite (Labels E) := by
  letI := noetherian E
  exact ComponentPointGroup.finite E
instance labelsFintype : Fintype (Labels E) := Fintype.ofFinite _
instance labelsDecidableEq : DecidableEq (Labels E) := Classical.decEq _
instance labelsTopology : TopologicalSpace (Labels E) := ⊥
instance labelsDiscrete : DiscreteTopology (Labels E) := ⟨rfl⟩

/-- Literal prime class, labelled by the genuine field-point quotient group. -/
def primeClass (p : PrimeSpectrum (NaiveOrthogonal.globalRing E)) : Labels E :=
  (ComponentPointGroup.classesEquiv E).symm
    (ConnectedComponents.mk ((ComponentAffine.globalIso E).inv.left p))

theorem primeClass_continuous : Continuous (primeClass E) := by
  letI := noetherian E
  letI : Finite (ConnectedComponents E.left) := scheme_connectedComponents_finite E.left
  letI : DiscreteTopology (ConnectedComponents E.left) := connectedComponents_discrete E.left
  exact continuous_of_discreteTopology.comp
    (ConnectedComponents.continuous_coe.comp (ComponentAffine.globalIso E).inv.left.continuous)

theorem primeClass_surjective : Function.Surjective (primeClass E) :=
  (ComponentPointGroup.classesEquiv E).symm.surjective.comp
    (ConnectedComponents.surjective_coe.comp (ComponentAffine.globalIso E).inv.left.homeomorph.surjective)

/-- Entire finite-function coordinate inclusion, constructed from clopen fibres. -/
def coordinates : (Labels E → K) →ₐ[K] NaiveOrthogonal.globalRing E :=
  FiniteComponentIdempotents.splitAlgebraMap (primeClass E) (primeClass_continuous E)

theorem coordinates_injective : Function.Injective (coordinates E) :=
  FiniteComponentIdempotents.splitAlgebraMap_injective _ _ (primeClass_surjective E)

/-- The split component group scheme, with the quotient group. -/
abbrev target : Over (NaiveOrthogonal.Base (A := K)) :=
  AffineEtaleReduction.affine (A := K) (Labels E → K)
instance targetGroup : GrpObj (target E) := FiniteFunctionGroup.schemeGroup
instance targetAffine : IsAffine (target E).left := inferInstanceAs
  (IsAffine (Spec (CommRingCat.of (Labels E → K))))

omit [IsAlgClosed K] in
theorem target_finite : IsFinite (target E).hom := by
  letI : Module.Finite K (Labels E → K) := FiniteComponentIdempotents.split_finiteEtale.1
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

omit [IsAlgClosed K] in
theorem target_etale : Algebra.Etale K (Labels E → K) :=
  FiniteComponentIdempotents.split_finiteEtale.2

/-- The scheme projection from the source. -/
def projection : E ⟶ target E :=
  (ComponentAffine.globalIso E).hom ≫ AffineEtaleReduction.affineMap (coordinates E)

theorem primeClass_point (p : ComponentPointGroup.Points E) :
    primeClass E ((ComponentAffine.globalIso E).hom.left (p.left (IsLocalRing.closedPoint K))) =
      ComponentPointGroup.projection E p := by
  change (ComponentPointGroup.classesEquiv E).symm
    (ConnectedComponents.mk ((ComponentAffine.globalIso E).inv.left
      ((ComponentAffine.globalIso E).hom.left _))) = _
  rw [← Scheme.Hom.comp_apply]
  simp only [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  change (ComponentPointGroup.classesEquiv E).symm
    ((ComponentPointGroup.classesEquiv E) (ComponentPointGroup.projection E p)) = _
  exact (ComponentPointGroup.classesEquiv E).symm_apply_apply _

/-- All field points retain every function coefficient at their class. -/
theorem projection_point (p : ComponentPointGroup.Points E) :
    p ≫ projection E = FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection E p) := by
  apply SemilinearPointFamily.points_ext
  intro f
  rw [projection, ← Category.assoc, ComponentAffine.fieldPointCoordinates_postcompose,
    FiniteFunctionGroup.evaluationPoint_coordinates]
  change ComponentAffine.fieldPointCoordinates (p ≫ (ComponentAffine.globalIso E).hom)
    (coordinates E f) = _
  rw [coordinates, FiniteComponentIdempotents.splitAlgebraMap_evaluation]
  congr 1
  change primeClass E ((Spec.map (CommRingCat.ofHom
    (ComponentAffine.fieldPointCoordinates (p ≫ (ComponentAffine.globalIso E).hom)).toRingHom))
      (⟨⊥, inferInstance⟩ : PrimeSpectrum K)) = _
  rw [ComponentAffine.fieldPointCoordinates_spec]
  have hb : (⟨⊥, inferInstance⟩ : PrimeSpectrum K) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  rw [hb]
  exact primeClass_point E p

/-- Categorical unit and product follow from the component
homomorphism and whole finite-etale map detection. -/
instance projection_isMonHom : IsMonHom (projection E) where
  one_hom := by
    rw [MonObj.one_eq_one,MonObj.one_eq_one]
    have h := projection_point E (1 : ComponentPointGroup.Points E)
    simpa only [map_one] using h.trans
      ((FiniteFunctionGroup.evaluationPointEquiv (E := K) (C := Labels E)).map_one)
  mul_hom := by
    letI : IsAffine (E ⊗ E).left := (EtaleReduction.product_geometry E).1
    letI : LocallyOfFiniteType (E ⊗ E).hom := (EtaleReduction.product_geometry E).2
    apply split_scheme_maps_ext (E ⊗ E)
    intro p
    have hp : p ≫ μ[E] = (p ≫ fst E E) * (p ≫ snd E E) := by
      rw [Hom.mul_def, ← comp_lift_assoc, lift_fst_snd]
      simp only [Category.id_comp]
    have ht : p ≫ (projection E ⊗ₘ projection E) ≫ μ[target E] =
        ((p ≫ fst E E) ≫ projection E) * ((p ≫ snd E E) ≫ projection E) := by
      rw [Hom.mul_def, ← Category.assoc]
      apply congrArg (fun z => z ≫ μ[target E])
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst]
      · simp only [Category.assoc, tensorHom_snd, lift_snd]
    rw [← Category.assoc, hp, projection_point, map_mul,
      FiniteFunctionGroup.evaluationPoint_mul, ht,
      projection_point, projection_point]

/-- The map on all primes is the component label. -/
theorem projection_prime (x : E.left) :
    (projection E).left x = FiniteComponentIdempotents.splitPrimePoint
      (primeClass E ((ComponentAffine.globalIso E).hom.left x)) := by
  exact FiniteComponentIdempotents.splitAlgebraMap_comap
    (primeClass E) (primeClass_continuous E) _

/-- Every target prime is attained by the projection. -/
theorem projection_surjective : Function.Surjective (projection E).left := by
  intro y
  obtain ⟨c,rfl⟩ := FiniteComponentIdempotents.splitPrimePoint_surjective y
  obtain ⟨p,hp⟩ := primeClass_surjective E c
  refine ⟨(ComponentAffine.globalIso E).inv.left p,?_⟩
  rw [projection_prime]
  have hi := congrArg (fun v : AffineEtaleReduction.affine (A := K)
      (NaiveOrthogonal.globalRing E) ⟶ AffineEtaleReduction.affine (A := K)
      (NaiveOrthogonal.globalRing E) => v.left p) (ComponentAffine.globalIso E).inv_hom_id
  change (ComponentAffine.globalIso E).hom.left
    ((ComponentAffine.globalIso E).inv.left p) = p at hi
  rw [hi]
  exact congrArg FiniteComponentIdempotents.splitPrimePoint hp

/-- Exact fibres are the connected components, with no reducedness
assumption on the source. -/
theorem projection_fibres (x y : E.left) :
    (projection E).left x = (projection E).left y ↔
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hi (z : E.left) : (ComponentAffine.globalIso E).inv.left
      ((ComponentAffine.globalIso E).hom.left z) = z := by
    have h := congrArg (fun v : E ⟶ E => v.left z) (ComponentAffine.globalIso E).hom_inv_id
    change (ComponentAffine.globalIso E).inv.left
      ((ComponentAffine.globalIso E).hom.left z) = z at h
    exact h
  rw [projection_prime,projection_prime]
  constructor
  · intro h
    have hh := FiniteComponentIdempotents.splitPrimePoint_injective h
    apply (ComponentPointGroup.classesEquiv E).symm.injective
    change (ComponentPointGroup.classesEquiv E).symm (ConnectedComponents.mk
      ((ComponentAffine.globalIso E).inv.left ((ComponentAffine.globalIso E).hom.left x))) =
      (ComponentPointGroup.classesEquiv E).symm (ConnectedComponents.mk
      ((ComponentAffine.globalIso E).inv.left ((ComponentAffine.globalIso E).hom.left y))) at hh
    rw [hi,hi] at hh
    exact hh
  · intro h
    apply congrArg FiniteComponentIdempotents.splitPrimePoint
    change (ComponentPointGroup.classesEquiv E).symm (ConnectedComponents.mk
      ((ComponentAffine.globalIso E).inv.left ((ComponentAffine.globalIso E).hom.left x))) =
      (ComponentPointGroup.classesEquiv E).symm (ConnectedComponents.mk
      ((ComponentAffine.globalIso E).inv.left ((ComponentAffine.globalIso E).hom.left y)))
    rw [hi,hi,h]

/-- The unique finite-etale factor of a group map is itself a
group map. All evaluations are derived from quotient representatives. -/
theorem factor_isMonHom {B : Type u} [CommRing B] [Algebra K B]
    [GrpObj (AffineEtaleReduction.affine (A := K) B)]
    (f : E ⟶ AffineEtaleReduction.affine (A := K) B) [IsMonHom f]
    (ψ : B →ₐ[K] (Labels E → K))
    (hψ : projection E ≫ AffineEtaleReduction.affineMap ψ = f) :
    IsMonHom (AffineEtaleReduction.affineMap ψ) := by
  have ht (p : ComponentPointGroup.Points E) :
      FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection E p) ≫
        AffineEtaleReduction.affineMap ψ = p ≫ f := by
    rw [← projection_point,Category.assoc,hψ]
  apply FiniteFunctionGroup.isMonHom_of_evaluations
  · have h := ht 1
    rw [map_one] at h
    have he : FiniteFunctionGroup.evaluationPoint (1 : Labels E) =
        (1 : ComponentPointGroup.Points (target E)) :=
      (FiniteFunctionGroup.evaluationPointEquiv (E := K) (C := Labels E)).map_one
    have hr : (1 : ComponentPointGroup.Points E) ≫ f = 1 := MonObj.one_comp f
    rw [he,hr] at h
    have hc := congrArg ComponentAffine.fieldPointCoordinates h
    simpa only [ComponentAffine.fieldPointCoordinates_postcompose,
      ComponentAffine.fieldPointCoordinates_one,FiniteFunctionGroup.extracted_counit_eq] using hc
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro p q
    change (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom K (fun _ : Labels E => K) (ComponentPointGroup.projection E p)).comp ψ)
      ((Pi.evalAlgHom K (fun _ : Labels E => K) (ComponentPointGroup.projection E q)).comp ψ)).comp
        (AffineEtaleReduction.comultiplication (A := K) B) =
      (Pi.evalAlgHom K (fun _ : Labels E => K)
        (ComponentPointGroup.projection E p * ComponentPointGroup.projection E q)).comp ψ
    have h : (FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection E p) ≫
          AffineEtaleReduction.affineMap ψ) *
        (FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection E q) ≫
          AffineEtaleReduction.affineMap ψ) =
        FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection E (p*q)) ≫
          AffineEtaleReduction.affineMap ψ := by
      rw [ht,ht,ht,MonObj.mul_comp]
    have hc := congrArg ComponentAffine.fieldPointCoordinates h
    simpa only [ComponentAffine.fieldPointCoordinates_mul,
      ComponentAffine.fieldPointCoordinates_postcompose,FiniteFunctionGroup.evaluationPoint_coordinates,
      map_mul] using hc

end LocalDensityMass.GeometricComponentModel

namespace LocalDensityMass.GeometricComponentModel
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Both true field-pullback projections retain affine finite-type geometry. -/
theorem field_geometry (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom] :
    IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E).left ∧
      LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E).hom := by
  letI : IsAffine ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsAffine E.left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := k))).obj E.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := k)))
  letI : IsAffineHom E.hom := isAffineHom_of_isAffine E.hom
  change IsAffine (pullback E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K)) ∧
    LocallyOfFiniteType (pullback.snd E.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K))
  exact ⟨inferInstance,inferInstance⟩
end LocalDensityMass.GeometricComponentModel
