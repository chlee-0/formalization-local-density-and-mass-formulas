import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisIdentityCore

/-! The identity quotient becomes the same identity component
under true scalar extension, including full nonreduced sources. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TopologicalSpace
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
omit [PerfectField k] [Algebra.IsAlgebraic k K] in
local instance identityGeometryLabels : Group (Labels (K := K) E) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) E))

/-- The geometric idempotent of same identity label. -/
def geometricIdentityIdempotent : K ⊗[k] NaiveOrthogonal.globalRing E :=
  FiniteComponentIdempotents.idempotent (tensorPrimeClass E) (tensorPrimeClass_continuous E) 1

/-- Whole identity coordinate extends to the same old idempotent. -/
theorem identityIdempotent_include :
    Algebra.TensorProduct.includeRight (R := k) (A := K) (identityIdempotent (K := K) E) =
      geometricIdentityIdempotent (K := K) E := by
  rw [identityIdempotent,descendedCoordinates_include]
  exact FiniteComponentIdempotents.splitAlgebraMap_single _ _ 1

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- All primes see precisely the identity class. -/
theorem geometricIdentityIdempotent_not_mem (p : PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E)) :
    geometricIdentityIdempotent (K := K) E ∉ p.asIdeal ↔ tensorPrimeClass E p = 1 :=
  FiniteComponentIdempotents.idempotent_not_mem _ _ _ _

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- Identity component is connected in the full tensor Spec. -/
theorem geometricIdentityBasicOpen_connected : _root_.IsConnected
    (PrimeSpectrum.basicOpen (geometricIdentityIdempotent (K := K) E) : Set (PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E))) := by
  obtain ⟨p₀,hp₀⟩ := tensorPrimeClass_surjective (K := K) E
    (@One.one (Labels (K := K) E) (identityGeometryLabels (K := K) E).toOne)
  let H : (fibre (K := K) E).left ≃ₜ PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E) :=
    { toFun := (tensorIso E).hom.left
      invFun := (tensorIso E).inv.left
      left_inv x := by
        rw [← Scheme.Hom.comp_apply,← Over.comp_left,Iso.hom_inv_id,Over.id_left]
        rfl
      right_inv x := by
        exact congrArg (fun f :
          AffineEtaleReduction.affine (A := K) (K ⊗[k] NaiveOrthogonal.globalRing E) ⟶
            AffineEtaleReduction.affine (A := K) (K ⊗[k] NaiveOrthogonal.globalRing E) =>
          f.left x) (tensorIso E).inv_hom_id
      continuous_toFun := (tensorIso E).hom.left.continuous
      continuous_invFun := (tensorIso E).inv.left.continuous }
  have he : (PrimeSpectrum.basicOpen (geometricIdentityIdempotent (K := K) E) : Set _) =
      H '' connectedComponent (H.symm p₀) := by
    ext p
    change geometricIdentityIdempotent (K := K) E ∉ p.asIdeal ↔ _
    rw [geometricIdentityIdempotent_not_mem]
    constructor
    · intro hp
      refine ⟨H.symm p,?_,H.apply_symm_apply p⟩
      apply ConnectedComponents.coe_eq_coe'.mp
      have h := congrArg (ComponentPointGroup.classesEquiv (fibre E)) (hp.trans hp₀.symm)
      change ConnectedComponents.mk ((tensorIso E).inv.left p) =
        ConnectedComponents.mk ((tensorIso E).inv.left p₀)
      simpa only [tensorPrimeClass,Equiv.apply_symm_apply] using h
    · rintro ⟨x,hx,rfl⟩
      have hc := ConnectedComponents.coe_eq_coe'.mpr hx
      have heq : tensorPrimeClass E (H x) = tensorPrimeClass E p₀ := by
        change (ComponentPointGroup.classesEquiv (fibre E)).symm (ConnectedComponents.mk (H.symm (H x))) =
          (ComponentPointGroup.classesEquiv (fibre E)).symm (ConnectedComponents.mk (H.symm p₀))
        rw [H.symm_apply_apply,hc]
      exact heq.trans hp₀
  rw [he]
  exact isConnected_connectedComponent.image H H.continuous.continuousOn

abbrev geometricIdentityRing := (K ⊗[k] NaiveOrthogonal.globalRing E) ⧸
  Ideal.span ({1-geometricIdentityIdempotent (K := K) E} : Set (K ⊗[k] NaiveOrthogonal.globalRing E))

local instance identityGeometryQCommRing : CommRing (identityRing (K := K) E) := inferInstance
local instance identityGeometryQAlgebra : Algebra k (identityRing (K := K) E) := inferInstance
local instance identityGeometryGeoQCommRing : CommRing (geometricIdentityRing (K := K) E) := inferInstance
local instance identityGeometryGeoQAlgebra : Algebra K (geometricIdentityRing (K := K) E) := inferInstance
local instance identityGeometryGeoQKappa : Algebra k (geometricIdentityRing (K := K) E) := inferInstance
local instance identityGeometryGeoQTower : IsScalarTower k K (geometricIdentityRing (K := K) E) := inferInstance

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- The geometric identity quotient is its localization. -/
theorem geometricIdentity_localization : IsLocalization.Away (geometricIdentityIdempotent (K := K) E)
    (geometricIdentityRing (K := K) E) :=
  IsLocalization.Away.quotient_of_isIdempotentElem (FiniteComponentIdempotents.idempotent_idem _ _ _)

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- The entire geometric quotient scheme is connected, without reducedness. -/
theorem geometricIdentity_connected : ConnectedSpace (PrimeSpectrum (geometricIdentityRing (K := K) E)) := by
  letI := geometricIdentity_localization (K := K) E
  let f := PrimeSpectrum.comap (algebraMap (K ⊗[k] NaiveOrthogonal.globalRing E) (geometricIdentityRing (K := K) E))
  have hi := (PrimeSpectrum.localization_away_isOpenEmbedding (geometricIdentityRing (K := K) E)
    (geometricIdentityIdempotent (K := K) E)).toIsInducing
  have hc : _root_.IsConnected (Set.range f) := by
    have hr : Set.range f = (PrimeSpectrum.basicOpen (geometricIdentityIdempotent (K := K) E) :
        Set (PrimeSpectrum (K ⊗[k] NaiveOrthogonal.globalRing E))) :=
      PrimeSpectrum.localization_away_comap_range (geometricIdentityRing (K := K) E) _
    rw [hr]
    exact geometricIdentityBasicOpen_connected (K := K) E
  apply connectedSpace_iff_univ.mpr
  refine ⟨?_,?_⟩
  · obtain ⟨x,⟨y,hy⟩⟩ := hc.nonempty
    exact ⟨y,Set.mem_univ _⟩
  · apply hi.isPreconnected_image.mp
    rw [Set.image_univ]
    exact hc.isPreconnected

/-- The quotient has a true coefficient map to the geometric quotient. -/
def identityGeometricMap : identityRing (K := K) E →ₐ[k] geometricIdentityRing (K := K) E := by
  let φ := (Ideal.Quotient.mkₐ k (Ideal.span ({1-geometricIdentityIdempotent (K := K) E} :
    Set (K ⊗[k] NaiveOrthogonal.globalRing E)))).comp Algebra.TensorProduct.includeRight
  apply Ideal.Quotient.liftₐ _ φ
  change Ideal.span ({1-identityIdempotent (K := K) E} : Set (NaiveOrthogonal.globalRing E)) ≤ RingHom.ker φ.toRingHom
  rw [Ideal.span_le]
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  change (Ideal.Quotient.mkₐ k _) (Algebra.TensorProduct.includeRight (1-identityIdempotent (K := K) E)) = 0
  rw [map_sub,map_one,identityIdempotent_include]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Entire left scalar map, retaining both and field coefficients. -/
def identityTensorMap : K ⊗[k] identityRing (K := K) E →ₐ[K] geometricIdentityRing (K := K) E :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (identityGeometricMap (K := K) E) (fun _ _ => show _ * _ = _ * _ from mul_comm _ _)

theorem identityTensorMap_tmul (a : K) (r : NaiveOrthogonal.globalRing E) :
    identityTensorMap (K := K) E (a ⊗ₜ[k] identityQuotient (K := K) E r) =
      (Ideal.Quotient.mkₐ K _) (a ⊗ₜ[k] r) := by
  change algebraMap K (geometricIdentityRing (K := K) E) a *
    (Ideal.Quotient.mkₐ K (Ideal.span ({1-geometricIdentityIdempotent (K := K) E} :
      Set (K ⊗[k] NaiveOrthogonal.globalRing E)))) ((1 : K) ⊗ₜ[k] r) = _
  rw [← (Ideal.Quotient.mkₐ K (Ideal.span ({1-geometricIdentityIdempotent (K := K) E} :
    Set (K ⊗[k] NaiveOrthogonal.globalRing E)))).commutes a,← map_mul]
  congr 1
  simp only [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.algebraMap_self,RingHom.id_apply,mul_one,one_mul]

/-- The same idempotent becomes one in the entire tensor quotient. -/
theorem identityTensorRawInverse_idempotent :
    Algebra.TensorProduct.map (AlgHom.id K K) (identityQuotient (K := K) E)
      (geometricIdentityIdempotent (K := K) E) = 1 := by
  rw [← identityIdempotent_include]
  have hu : identityQuotient (K := K) E (identityIdempotent (K := K) E) = 1 := by
    have hz : identityQuotient (K := K) E (1-identityIdempotent (K := K) E) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one] at hz
    exact (sub_eq_zero.mp hz).symm
  change 1 ⊗ₜ[k] identityQuotient (K := K) E (identityIdempotent (K := K) E) = 1
  rw [hu]
  rfl

/-- True whole inverse, from the tensor quotient relation. -/
def identityTensorInverse : geometricIdentityRing (K := K) E →ₐ[K] K ⊗[k] identityRing (K := K) E := by
  apply Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.map (AlgHom.id K K) (identityQuotient (K := K) E))
  change Ideal.span ({1-geometricIdentityIdempotent (K := K) E} : Set (K ⊗[k] NaiveOrthogonal.globalRing E)) ≤
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) (identityQuotient (K := K) E)).toRingHom
  rw [Ideal.span_le]
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  change Algebra.TensorProduct.map _ _ (1-geometricIdentityIdempotent (K := K) E) = 0
  rw [map_sub,map_one,identityTensorRawInverse_idempotent,sub_self]

/-- True scalar equivalence with the same geometric identity component. -/
def identityTensorEquiv : K ⊗[k] identityRing (K := K) E ≃ₐ[K] geometricIdentityRing (K := K) E where
  __ := identityTensorMap (K := K) E
  invFun := identityTensorInverse (K := K) E
  left_inv z := by
    change identityTensorInverse (K := K) E (identityTensorMap (K := K) E z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a x =>
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      change identityTensorInverse (K := K) E (identityTensorMap (K := K) E
        (a ⊗ₜ[k] identityQuotient (K := K) E r)) = a ⊗ₜ[k] identityQuotient (K := K) E r
      rw [identityTensorMap_tmul]
      rfl
  right_inv z := by
    change identityTensorMap (K := K) E (identityTensorInverse (K := K) E z) = z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    change identityTensorMap (K := K) E (identityTensorInverse (K := K) E
      ((Ideal.Quotient.mkₐ K (Ideal.span ({1-geometricIdentityIdempotent (K := K) E} :
        Set (K ⊗[k] NaiveOrthogonal.globalRing E)))) r)) = _
    induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a r =>
      change identityTensorMap (K := K) E (a ⊗ₜ[k] identityQuotient (K := K) E r) = _
      exact identityTensorMap_tmul E a r

/-- The scalar extension of identity fibre is connected. -/
theorem identity_geometricallyConnected : ConnectedSpace (PrimeSpectrum (K ⊗[k] identityRing (K := K) E)) := by
  letI := geometricIdentity_connected (K := K) E
  let H := PrimeSpectrum.homeomorphOfRingEquiv (identityTensorEquiv (K := K) E).symm.toRingEquiv
  exact H.surjective.connectedSpace H.continuous

/-- The base-field identity fibre is connected, by the surjective field pullback, without a connectedness certificate. -/
theorem identity_connected : ConnectedSpace (identityObject (K := K) E).left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  letI : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  letI : Surjective (CategoryTheory.Limits.pullback.fst (identityObject (K := K) E).hom b) :=
    inferInstance
  let i := LeftTensorGroup.iso (k := k) (identityRing (K := K) E) K
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := K) (K ⊗[k] identityRing (K := K) E)).left :=
    identity_geometricallyConnected (K := K) E
  letI : ConnectedSpace ((Over.pullback b).obj (identityObject (K := K) E)).left :=
    i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous
  letI : ConnectedSpace (CategoryTheory.Limits.pullback (identityObject (K := K) E).hom b : Scheme) :=
    inferInstanceAs (ConnectedSpace ((Over.pullback b).obj (identityObject (K := K) E)).left)
  exact (CategoryTheory.Limits.pullback.fst (identityObject (K := K) E).hom b).surjective.connectedSpace
    (CategoryTheory.Limits.pullback.fst (identityObject (K := K) E).hom b).continuous

/-- The full coordinate quotient makes the same identity inclusion closed. -/
theorem identityInclusion_closed : IsClosedImmersion (identityInclusion (K := K) E).left := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (identityQuotient (K := K) E).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  change IsClosedImmersion (Spec.map (CommRingCat.ofHom (identityQuotient (K := K) E).toRingHom) ≫ _)
  infer_instance

end LocalDensityMass.ComponentGalois
