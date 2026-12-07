import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphismCore
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AugmentedIdempotentKernelCore
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Identity unit fibre of the component projection. Full
augmentation ideals and unique factors on every scheme test are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
attribute [local instance] algebraPointGroup
local instance identityLabelsGroup : Group (Labels (K := K) E) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) E))
local instance identityTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)) := targetGroup (K := K) E
local instance identitySchemeTargetGroup : GrpObj (invariantScheme (K := K) E) := targetGroup (K := K) E
local instance identityProjectionHom : IsMonHom (componentProjection (K := K) E) := componentProjection_isMonHom (K := K) E

/-- The identity characteristic function is invariant because every
scalar automorphism fixes the group identity. -/
def identityFunction : invariantAlgebra (K := K) E := by
  refine ⟨Pi.single 1 1,?_⟩
  intro σ
  funext c
  change σ ((Pi.single 1 (1 : K) : Labels (K := K) E → K) (componentMulEquiv E σ c)) =
    (Pi.single 1 (1 : K) : Labels (K := K) E → K) c
  have hs : componentMulEquiv E σ c = 1 ↔ c = 1 := by
    constructor
    · intro h
      apply (componentMulEquiv E σ).injective
      exact h.trans (map_one _).symm
    · intro h
      rw [h,map_one]
  simp only [Pi.single_apply]
  by_cases hc : c = 1
  · rw [if_pos (hs.mpr hc),if_pos hc,map_one]
  · rw [if_neg (fun h => hc (hs.mp h)),if_neg hc,map_zero]

theorem identityFunction_counit : counit (K := K) E (identityFunction (K := K) E) = 1 := by
  apply (algebraMap k K).injective
  rw [counit_coefficient,map_one]
  exact Pi.single_eq_same _ _

/-- All invariant coefficients restrict to their base field
counit along the identity function. -/
theorem identityFunction_mul (b : invariantAlgebra (K := K) E) :
    b * identityFunction (K := K) E = algebraMap k _ (counit (K := K) E b) * identityFunction (K := K) E := by
  apply Subtype.ext
  funext c
  change b.val c * (Pi.single 1 (1 : K) : Labels (K := K) E → K) c =
    algebraMap k K (counit (K := K) E b) * (Pi.single 1 (1 : K) : Labels (K := K) E → K) c
  by_cases hc : c = 1
  · subst c
    rw [Pi.single_eq_same,mul_one,mul_one,counit_coefficient]
  · simp only [Pi.single_apply,if_neg hc,mul_zero]

/-- Gamma identity idempotent, without a component certificate. -/
def identityIdempotent : NaiveOrthogonal.globalRing E :=
  descendedCoordinates (K := K) E (identityFunction (K := K) E)

theorem identityIdempotent_idem : IsIdempotentElem (identityIdempotent (K := K) E) :=
  (AugmentedIdempotentKernel.identity_idempotent _ _ (identityFunction_counit (K := K) E)
    (identityFunction_mul (K := K) E)).map (descendedCoordinates (K := K) E)

/-- The entire identity-fibre ideal is its idempotent complement. -/
theorem identityIdeal : Ideal.map (descendedCoordinates (K := K) E).toRingHom
    (RingHom.ker (counit (K := K) E).toRingHom) =
      Ideal.span ({1-identityIdempotent (K := K) E} : Set (NaiveOrthogonal.globalRing E)) :=
  AugmentedIdempotentKernel.coordinate_ideal _ _ (identityFunction_counit (K := K) E) (identityFunction_mul (K := K) E) _

abbrev identityRing := NaiveOrthogonal.globalRing E ⧸
  Ideal.span ({1-identityIdempotent (K := K) E} : Set (NaiveOrthogonal.globalRing E))
def identityQuotient : NaiveOrthogonal.globalRing E →ₐ[k] identityRing (K := K) E := Ideal.Quotient.mkₐ k _
def identityObject := AffineEtaleReduction.affine (A := k) (identityRing (K := K) E)
def identityInclusion : identityObject (K := K) E ⟶ E :=
  AffineEtaleReduction.affineMap (identityQuotient (K := K) E) ≫ (ComponentAffine.globalIso E).inv

/-- Full quotient has its localization at the idempotent. -/
theorem identity_localization : IsLocalization.Away (identityIdempotent (K := K) E) (identityRing (K := K) E) :=
  AugmentedIdempotentKernel.localization _ _ (identityFunction_counit (K := K) E) (identityFunction_mul (K := K) E) _

/-- Every scheme test, including nonaffine and nonreduced tests, has a unique
identity-fibre lift. Global Gamma has no added geometry assumptions. -/
theorem identity_allScheme_factor (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E)
    (hp : p ≫ componentProjection (K := K) E = 1) :
    ∃! q : X ⟶ identityObject (K := K) E, q ≫ identityInclusion (K := K) E = p := by
  let R := NaiveOrthogonal.globalRing E
  let e := ComponentAffine.globalIso E
  let B := AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)
  let U := AffineEtaleReduction.affine (A := k) (identityRing (K := K) E)
  letI : GrpObj B := targetGroup (K := K) E
  let π : E ⟶ B := componentProjection (K := K) E
  let i : U ⟶ E := identityInclusion (K := K) E
  change p ≫ π = (1 : X ⟶ B) at hp
  change ∃! q : X ⟶ U, q ≫ i = p
  let φ := NaiveOrthogonal.affineOverHomEquiv R X (p ≫ e.hom)
  have hf : φ.comp (descendedCoordinates (K := K) E) =
      (Algebra.ofId k (NaiveOrthogonal.globalRing X)).comp (counit (K := K) E) := by
    have h := congrArg (fun f : X ⟶ B =>
      NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X f) hp
    change NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X
      (p ≫ (e.hom ≫ AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E))) = _ at h
    rw [← Category.assoc,ComponentAffine.coordinates_spec_comp] at h
    have hu : NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X
        (1 : X ⟶ B) =
        (Algebra.ofId k (NaiveOrthogonal.globalRing X)).comp (counit (K := K) E) :=
      (schemePointsMulEquiv (K := K) E X).map_one
    change φ.comp (descendedCoordinates (K := K) E) =
      NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X (1 : X ⟶ B) at h
    exact h.trans hu
  obtain ⟨ψ,hψ,hu⟩ := AugmentedIdempotentKernel.unique_factor _ _ (identityFunction_counit (K := K) E)
    (identityFunction_mul (K := K) E) (descendedCoordinates (K := K) E) φ hf
  let q : X ⟶ U := (NaiveOrthogonal.affineOverHomEquiv (identityRing (K := K) E) X).symm ψ
  have he : NaiveOrthogonal.affineOverHomEquiv (identityRing (K := K) E) X q = ψ :=
    (NaiveOrthogonal.affineOverHomEquiv (identityRing (K := K) E) X).apply_symm_apply ψ
  refine ⟨q,?_,?_⟩
  · apply (cancel_mono e.hom).mp
    change (q ≫ (AffineEtaleReduction.affineMap (identityQuotient (K := K) E) ≫ e.inv)) ≫
      e.hom = p ≫ e.hom
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
    rw [ComponentAffine.coordinates_spec_comp,he]
    exact hψ
  · intro q' hq'
    apply (NaiveOrthogonal.affineOverHomEquiv (identityRing (K := K) E) X).injective
    rw [he]
    apply hu
    have hraw : q' ≫ AffineEtaleReduction.affineMap (identityQuotient (K := K) E) = p ≫ e.hom := by
      have h := congrArg (fun f : X ⟶ E => f ≫ e.hom) hq'
      change (q' ≫ (AffineEtaleReduction.affineMap (identityQuotient (K := K) E) ≫ e.inv)) ≫
        e.hom = p ≫ e.hom at h
      simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using h
    have h := congrArg (NaiveOrthogonal.affineOverHomEquiv R X) hraw
    rw [ComponentAffine.coordinates_spec_comp] at h
    exact h

/-- Entire quotient inclusion has the identity composite. -/
theorem identityInclusion_identity : identityInclusion (K := K) E ≫ componentProjection (K := K) E = 1 := by
  let B := AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)
  let U := AffineEtaleReduction.affine (A := k) (identityRing (K := K) E)
  let e := ComponentAffine.globalIso E
  letI : GrpObj B := targetGroup (K := K) E
  change (AffineEtaleReduction.affineMap (identityQuotient (K := K) E) ≫ e.inv) ≫
    (e.hom ≫ AffineEtaleReduction.affineMap (descendedCoordinates (K := K) E)) = (1 : U ⟶ B)
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  apply (NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) U).injective
  rw [ComponentAffine.coordinates_spec_comp]
  have hu : NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) U
      (1 : U ⟶ B) =
      (Algebra.ofId k (NaiveOrthogonal.globalRing U)).comp (counit (K := K) E) :=
    (schemePointsMulEquiv (K := K) E U).map_one
  rw [hu]
  apply (AugmentedIdempotentKernel.factor_iff _ _ (identityFunction_counit (K := K) E)
    (identityFunction_mul (K := K) E) (descendedCoordinates (K := K) E) _).mpr
  have hq := ComponentAffine.coordinates_spec_comp (NaiveOrthogonal.globalRing E)
    (identityRing (K := K) E) U (𝟙 _) (identityQuotient (K := K) E)
  simp only [Category.id_comp] at hq
  rw [hq,AlgHom.comp_apply]
  have hz : identityQuotient (K := K) E (1-identityIdempotent (K := K) E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact (congrArg (NaiveOrthogonal.affineOverHomEquiv (identityRing (K := K) E)
    U (𝟙 _)) hz).trans (map_zero _)

/-- Quotient represents the component-projection kernel. -/
def identityRepresented : (GroupSchemeKernel.pointPresheaf (componentProjection (K := K) E) ⋙ forget GrpCat).RepresentableBy
    (identityObject (K := K) E) where
  homEquiv {X} := {
    toFun q := ⟨q ≫ identityInclusion (K := K) E,by
      change (q ≫ identityInclusion (K := K) E) ≫ componentProjection (K := K) E = 1
      rw [Category.assoc,identityInclusion_identity,MonObj.comp_one]⟩
    invFun p := Classical.choose (identity_allScheme_factor (K := K) E X p.val p.property)
    left_inv q := by
      exact ((Classical.choose_spec (identity_allScheme_factor (K := K) E X
        (q ≫ identityInclusion (K := K) E) (by rw [Category.assoc,identityInclusion_identity,MonObj.comp_one]))).2 q rfl).symm
    right_inv p := Subtype.ext (Classical.choose_spec (identity_allScheme_factor (K := K) E X p.val p.property)).1 }
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

/-- All-scheme identity-fibre group, derived from its kernel. -/
def identityGroup : GrpObj (identityObject (K := K) E) :=
  GrpObj.ofRepresentableBy _ (GroupSchemeKernel.pointPresheaf (componentProjection (K := K) E)) (identityRepresented (K := K) E)

/-- Every scheme test has the same group-kernel equivalence. -/
def identityPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := identityGroup (K := K) E
    (X ⟶ identityObject (K := K) E) ≃* (GroupSchemeKernel.pointHom (componentProjection (K := K) E) X).ker := by
  letI := identityGroup (K := K) E
  exact { toEquiv := (identityRepresented (K := K) E).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _
            (GroupSchemeKernel.pointPresheaf (componentProjection (K := K) E)) (identityRepresented (K := K) E)).hom.app (op X)).hom.map_mul }

/-- Inclusion hom on every scheme test, with no Gamma assumptions. -/
def identityPointInclusion (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := identityGroup (K := K) E
    (X ⟶ identityObject (K := K) E) →* (X ⟶ E) := by
  letI := identityGroup (K := K) E
  exact (GroupSchemeKernel.pointHom (componentProjection (K := K) E) X).ker.subtype.comp
    (identityPointsMulEquiv E X).toMonoidHom

/-- The identity inclusion preserves the entire group structure. -/
theorem identityInclusion_isMonHom :
    letI := identityGroup (K := K) E
    IsMonHom (identityInclusion (K := K) E) := by
  letI := identityGroup (K := K) E
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact (identityPointInclusion (K := K) E (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (identityPointInclusion (K := K) E (identityObject E ⊗ identityObject E)).map_mul (fst _ _) (snd _ _)
    change (fst (identityObject E) (identityObject E) * snd _ _) ≫ identityInclusion E = _ at h
    change (fst (identityObject E) (identityObject E) * snd _ _) ≫ identityInclusion E =
      (identityInclusion E ⊗ₘ identityInclusion E) ≫ μ
    rw [h]
    change (fst (identityObject E) (identityObject E) ≫ identityInclusion E) *
      (snd (identityObject E) (identityObject E) ≫ identityInclusion E) = _
    rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- The exact identity fibre is a normal kernel on every scheme test. -/
theorem identityPointKernel_normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (componentProjection (K := K) E) X).ker.Normal := inferInstance

/-- Whole identity inclusion is an open immersion from its literal localization. -/
theorem identityInclusion_open : IsOpenImmersion (identityInclusion (K := K) E).left := by
  letI := identity_localization (K := K) E
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (identityQuotient (K := K) E).toRingHom)) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (NaiveOrthogonal.globalRing E) (identityRing (K := K) E))))
    exact IsOpenImmersion.of_isLocalization (identityIdempotent (K := K) E)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (identityQuotient (K := K) E).toRingHom) ≫ _)
  infer_instance

/-- Smoothness restricts to the open identity fibre. -/
theorem identity_smooth [Smooth E.hom] : Smooth (identityObject (K := K) E).hom := by
  letI := identityInclusion_open (K := K) E
  have he : (identityInclusion (K := K) E).left ≫ E.hom = (identityObject (K := K) E).hom :=
    (identityInclusion (K := K) E).w
  rw [← he]
  infer_instance

end LocalDensityMass.ComponentGalois
