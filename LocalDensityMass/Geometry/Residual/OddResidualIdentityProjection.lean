import LocalDensityMass.Geometry.Residual.SymplecticFiniteQuotient
import LocalDensityMass.Geometry.Residual.ResidualSupportedFactorBasic
import LocalDensityMass.Geometry.Residual.OddResidualNormalUnipotence
import LocalDensityMass.Geometry.Residual.ResidualIdentityFactor

/-! Same odd residual factors are geometrically connected. Their
supported product morphisms factor through H0, giving group sections and normal-image projection on every scheme test. -/
noncomputable section
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

attribute [local instance] oddIdentityFactorGroup
local instance oddIdentityFactorAffine (i : ℕ) : IsAffine (Over.mk (L.residualReducedQuadraticProjection D i)).left :=
  (L.residualReducedQuadratic_geometry D i).1
local instance oddIdentityFactorFinite (i : ℕ) : LocallyOfFiniteType (Over.mk (L.residualReducedQuadraticProjection D i)).hom :=
  (L.residualReducedQuadratic_geometry D i).2

/-- Quotient-polar comparison kills every finite quotient
of the same reduced odd factor's geometric point group. -/
theorem residualReducedOdd_finite_point_quotient (i : ℕ) (ho : Odd (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
    (C : Type u) [Group C] [Finite C]
    (φ : (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →* C) :
    ∀ p, φ p = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  let e := L.residualReducedOddPolarMulEquiv D i ho r hQr hr
  have h := Quadratic.symplectic_finite_quotient_eq_one _
    (Quadratic.quotientPolar_isAlt _ r hr)
    (Quadratic.quotientPolar_nondegenerate _ r hr (L.residualPolarKernel_eq_line D i ho r hQr hr))
    (φ.comp e.symm.toMonoidHom)
  intro p
  have hp := h (e p)
  change φ (e.symm (e p)) = 1 at hp
  rw [e.symm_apply_apply] at hp
  exact hp

/-- The finite field-point component group controls all geometric
components by its retained prime-class bijection, not by point-density alone. -/
theorem residualReducedOdd_geometric_connected (i : ℕ) (ho : Odd (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    ConnectedSpace ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (Over.mk (L.residualReducedQuadraticProjection D i))).left := by
  let E := Over.mk (L.residualReducedQuadraticProjection D i)
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) K
  let G := (Over.pullback d).obj E
  letI : GrpObj G := Functor.grpObjObj
  letI : IsAffine G.left := (GeometricComponentModel.field_geometry (K := K) E).1
  letI : LocallyOfFiniteType G.hom := (GeometricComponentModel.field_geometry (K := K) E).2
  let C := ComponentPointGroup.Group G
  letI : Group C := Con.group (ComponentPointGroup.congruence G)
  letI : TopologicalSpace.NoetherianSpace G.left := GeometricComponentModel.noetherian G
  letI : Finite C := ComponentPointGroup.finite G
  let e := ScalarFiber.pointsMulEquiv d E
  let φ := (ComponentPointGroup.projection G).comp e.symm.toMonoidHom
  have hp := L.residualReducedOdd_finite_point_quotient D i ho K C φ
  have hc : ∀ c : C, c = 1 := by
    intro c
    refine Quotient.inductionOn c ?_
    intro p
    have h := hp (e p)
    change ComponentPointGroup.projection G (e.symm (e p)) = 1 at h
    rw [e.symm_apply_apply] at h
    exact h
  let z := η[G].left (IsLocalRing.closedPoint K)
  have hu : connectedComponent z = (Set.univ : Set G.left) := by
    ext x
    simp only [Set.mem_univ,iff_true]
    apply ConnectedComponents.coe_eq_coe'.mp
    apply (ComponentPointGroup.classesEquiv G).symm.injective
    exact (hc _).trans (hc _).symm
  apply connectedSpace_iff_univ.mpr
  rw [← hu]
  exact isConnected_connectedComponent

/-- Scalar projection descends connectedness to the residue field
scheme. No connectedness or component certificate is received. -/
theorem residualReducedOdd_connected (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    ConnectedSpace (Over.mk (L.residualReducedQuadraticProjection D i)).left := by
  let E := Over.mk (L.residualReducedQuadraticProjection D i)
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  letI : Surjective d := ⟨fun x => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩
  letI : Surjective (pullback.fst E.hom d) := by infer_instance
  letI : ConnectedSpace (pullback E.hom d : Scheme) := L.residualReducedOdd_geometric_connected D i ho (AlgebraicClosure κ)
  exact (pullback.fst E.hom d).surjective.connectedSpace (pullback.fst E.hom d).continuous

attribute [local instance] oddIdentityProductGroup
local instance oddIdentityOwnGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance oddIdentityOwnInclusionHom : IsMonHom (L.residualIdentityInclusion D) :=
  L.residualIdentityInclusion_isMonHom D
local instance oddIdentityOwnInclusionOpen : IsOpenImmersion (L.residualIdentityInclusion D).left :=
  L.residualIdentityInclusion_open D
local instance oddIdentityOwnInclusionClosed : IsClosedImmersion (L.residualIdentityInclusion D).left :=
  L.residualIdentityInclusion_closed D

/-- H0's odd-factor projection. -/
def residualOddIdentityProjection (i : ℕ) : L.residualIdentityObject D ⟶
    Over.mk (L.residualReducedQuadraticProjection D i) :=
  L.residualIdentityInclusion D ≫ L.residualProductProjection D i

theorem residualOddIdentityProjection_isMonHom (i : ℕ) : IsMonHom (L.residualOddIdentityProjection D i) := by
  letI := L.residualProductProjection_isMonHom D i
  exact inferInstanceAs (IsMonHom (L.residualIdentityInclusion D ≫ L.residualProductProjection D i))

/-- Odd-factor connectedness forces its whole supported group map
through same H0's true clopen inclusion. -/
def residualOddIdentitySection (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    Over.mk (L.residualReducedQuadraticProjection D i) ⟶ L.residualIdentityObject D := by
  letI := L.residualReducedOdd_connected D i ho
  letI := L.residualSupportedFactor_isMonHom D i
  exact ConnectedOpenSubgroup.factor (L.residualIdentityInclusion D) (L.residualSupportedFactor D i)

theorem residualOddIdentitySection_triangle (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    L.residualOddIdentitySection D i ho ≫ L.residualIdentityInclusion D = L.residualSupportedFactor D i := by
  letI := L.residualReducedOdd_connected D i ho
  letI := L.residualSupportedFactor_isMonHom D i
  exact ConnectedOpenSubgroup.factor_triangle _ _

theorem residualOddIdentitySection_isMonHom (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    IsMonHom (L.residualOddIdentitySection D i ho) := by
  letI := L.residualReducedOdd_connected D i ho
  letI := L.residualSupportedFactor_isMonHom D i
  exact ConnectedOpenSubgroup.factor_isMonHom _ _

/-- The whole scheme section is a right inverse, not a choice of
geometric point lifts. Its ambient triangle is retained separately. -/
theorem residualOddIdentitySection_projection (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    L.residualOddIdentitySection D i ho ≫ L.residualOddIdentityProjection D i = 𝟙 _ := by
  rw [residualOddIdentityProjection,← Category.assoc,L.residualOddIdentitySection_triangle D i ho,
    L.residualSupportedFactor_projection D i i,L.residualSupportedFactorLeg_own D i]

/-- Section proves surjectivity on every scheme test for this projection. -/
theorem residualOddIdentityProjection_points_surjective (i : ℕ) (ho : Odd (L.residualDimension D i))
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Surjective (fun p : X ⟶ L.residualIdentityObject D => p ≫ L.residualOddIdentityProjection D i) := by
  intro p
  refine ⟨p ≫ L.residualOddIdentitySection D i ho,?_⟩
  change (p ≫ L.residualOddIdentitySection D i ho) ≫ L.residualOddIdentityProjection D i = p
  rw [Category.assoc,L.residualOddIdentitySection_projection D i ho,Category.comp_id]

/-- Every field pullback retains the same section and both maps. -/
theorem residualOddIdentity_field_retract (i : ℕ) (ho : Odd (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    T.map (L.residualOddIdentitySection D i ho) ≫ T.map (L.residualOddIdentityProjection D i) = 𝟙 _ := by
  dsimp only
  rw [← Functor.map_comp,L.residualOddIdentitySection_projection D i ho]
  exact (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map_id _

variable (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

omit [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- H0 normality projects to the full odd factor by the
constructed scheme section. No projected-normality certificate is received. -/
theorem residualOddIdentity_normal_image (i : ℕ) (ho : Odd (L.residualDimension D i))
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    letI := L.residualOddIdentityProjection_isMonHom D i
    (GroupSchemeKernel.pointHom (f ≫ L.residualOddIdentityProjection D i)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal := by
  letI := L.residualOddIdentityProjection_isMonHom D i
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  let α := GroupSchemeKernel.pointHom f X
  let β := GroupSchemeKernel.pointHom (L.residualOddIdentityProjection D i) X
  have he : GroupSchemeKernel.pointHom (f ≫ L.residualOddIdentityProjection D i) X = β.comp α := by
    apply MonoidHom.ext
    intro p
    change p ≫ (f ≫ L.residualOddIdentityProjection D i) = (p ≫ f) ≫ L.residualOddIdentityProjection D i
    exact (Category.assoc p f (L.residualOddIdentityProjection D i)).symm
  rw [he,MonoidHom.range_comp]
  exact Subgroup.Normal.map hnormal β (L.residualOddIdentityProjection_points_surjective D i ho X)

/-- Same H0 kills every odd projection of a normal unitriangular
image. Both projection surjectivity and its normality are constructed internally. -/
theorem residualOddIdentity_unitriangular_normal_eq_one (i : ℕ) (ho : Odd (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    f ≫ L.residualOddIdentityProjection D i = 1 := by
  letI := L.residualOddIdentityProjection_isMonHom D i
  exact L.residualReducedOdd_unitriangular_normal_morphism_eq_one D i ho E hE
    (f ≫ L.residualOddIdentityProjection D i) (L.residualOddIdentity_normal_image D E i ho f hnormal)

/-- Entire odd-factor triviality retains every receiving scheme. -/
theorem residualOddIdentity_unitriangular_normal_allScheme (i : ℕ) (ho : Odd (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ E) :
    (p ≫ f) ≫ L.residualOddIdentityProjection D i = 1 := by
  rw [Category.assoc,L.residualOddIdentity_unitriangular_normal_eq_one D E i ho hE f hnormal,MonObj.comp_one]

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Ordinary affine Smooth inputs supply reducedness and finite type internally. -/
theorem residualOddIdentity_smooth_unitriangular_normal_eq_one [Smooth E.hom]
    (i : ℕ) (ho : Odd (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    f ≫ L.residualOddIdentityProjection D i = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualOddIdentity_unitriangular_normal_eq_one D E i ho hE f hnormal

end LocalDensityMass.BasedLattice
