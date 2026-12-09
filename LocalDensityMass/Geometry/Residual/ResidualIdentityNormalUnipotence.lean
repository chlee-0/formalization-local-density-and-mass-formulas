import LocalDensityMass.Geometry.Residual.EvenResidualIdentityActors
import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetry

/-! The H0 kills normal unitriangular images. Even normality
uses only constructed two-symmetry actor lifts; odd projections retain their
proved group sections. No reductivity definition or equivalence
between universal unipotence and embeddings is silently supplied. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.StableNormalImage
variable {E H G : Type u} [Group E] [Group H] [Group G]

/-- A normal image remains stable under actors in the receiving range,
without assuming surjectivity onto the whole target. -/
theorem range_conj_comp (α : E →* H) (β : H →* G) (hn : α.range.Normal)
    (g : G) (hg : g ∈ β.range) (x : G) (hx : x ∈ (β.comp α).range) :
    g*x*g⁻¹ ∈ (β.comp α).range := by
  obtain ⟨h,rfl⟩ := hg
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,hq⟩ := hn.conj_mem (α p) ⟨p,rfl⟩ h
  refine ⟨q,?_⟩
  change β (α q) = _
  rw [hq,map_mul,map_mul,map_inv]
  rfl

end LocalDensityMass.StableNormalImage
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance identityNormalFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance identityNormalFactorAffine (i : ℕ) : IsAffine (Over.mk (L.residualReducedQuadraticProjection D i)).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance identityNormalIdentityGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance identityNormalProductGroup : GrpObj (L.residualProductTarget D) :=
  L.residualProductGroup D
local instance identityNormalInclusionHom : IsMonHom (L.residualIdentityInclusion D) :=
  L.residualIdentityInclusion_isMonHom D
local instance identityNormalProjectionHom (i : ℕ) : IsMonHom (L.residualOddIdentityProjection D i) :=
  L.residualOddIdentityProjection_isMonHom D i

/-- H0 point projection followed by the retained full scalar quadratic
isometry comparison. The earlier projection is defined at every index. -/
def residualIdentityOrthogonalHom (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) →*
      Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) := by
  letI := L.residualModule D i
  exact (L.residualReducedOrthogonalMulEquiv D i K).toMonoidHom.comp
    (GroupSchemeKernel.pointHom (L.residualOddIdentityProjection D i) _)

/-- Every even-symmetry actor is in the H0 projection
range, over every receiving field. Both whole lift triangles were
proved before this subgroup-closure step. No component certificate is input. -/
theorem residualIdentityOrthogonalHom_even_range (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) ≤
      (L.residualIdentityOrthogonalHom D i K).range := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v,hv,w,hw,rfl⟩
  obtain ⟨p,_,hp⟩ := L.exists_residualSymmetryPairIdentityLift D i K v hv w hw
  refine ⟨p,?_⟩
  change L.residualReducedOrthogonalMulEquiv D i K (p ≫ L.residualOddIdentityProjection D i) = _
  rw [hp,map_mul,map_inv,L.residualSymmetryPoint_orthogonal D i K,
    L.residualSymmetryPoint_orthogonal D i K,Quadratic.quadraticSymmetry_inv]

variable (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

omit [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- H0 normality implies conjugation stability under its constructed
EVEN actors. Full H_i normality and full projection surjectivity are neither
received nor asserted. -/
theorem residualIdentity_normal_even_actors (i : ℕ)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    let K := AlgebraicClosure κ
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    let ρ := (L.residualIdentityOrthogonalHom D i K).comp
      (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := κ) K))
    ∀ g ∈ Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)),
      ∀ x ∈ ρ.range, g*x*g⁻¹ ∈ ρ.range := by
  letI := L.residualModule D i
  dsimp only
  intro g hg x hx
  exact StableNormalImage.range_conj_comp _ _ hnormal g
    (L.residualIdentityOrthogonalHom_even_range D i (AlgebraicClosure κ) hg) x hx

/-- Same even H0 projection is the whole trivial scheme map for an
ordinary normal unitriangular image. All even-actor lifts/normality/regular
polar geometry/fixed vectors are constructed internally; rank two and zero
are retained by the proved linear criterion. -/
theorem residualEvenIdentity_unitriangular_normal_eq_one (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    f ≫ L.residualOddIdentityProjection D i = 1 := by
  let K := AlgebraicClosure κ
  let X := AffineEtaleReduction.affine (A := κ) K
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let ρ := (L.residualIdentityOrthogonalHom D i K).comp (GroupSchemeKernel.pointHom f X)
  have hp := Quadratic.orthogonal_even_normal_image_eq_one Q E ρ
    (SchemeLinear.points_isTwoGroup_of_unitriangular E hE X)
    (L.residualEvenPolar_nondegenerate D (K := K) i he)
    (L.residualIdentity_normal_even_actors D E i f hnormal)
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  have h := (L.residualReducedOrthogonalMulEquiv D i K).injective
    ((hp p).trans (L.residualReducedOrthogonalMulEquiv D i K).map_one.symm)
  change (p ≫ f) ≫ L.residualOddIdentityProjection D i = 1 at h
  exact (Category.assoc p f (L.residualOddIdentityProjection D i)).symm.trans
    (h.trans (MonObj.comp_one p).symm)

/-- All odd/even projections jointly detect the whole H0 morphism.
Zero/omitted factors and the empty product are retained by the old
all-index product equivalence. No reductivity certificate is an input. -/
theorem residualIdentity_unitriangular_normal_eq_one
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  let j := L.residualIdentityInclusion D
  letI := L.residualIdentityInclusion_closed D
  letI : Mono j := Over.mono_of_mono_left j
  apply (cancel_mono j).mp
  apply (L.residualProductPointsMulEquiv D E).injective
  funext i
  letI := L.residualProductProjection_isMonHom D i
  change (f ≫ L.residualIdentityInclusion D) ≫ L.residualProductProjection D i =
    (1 ≫ L.residualIdentityInclusion D) ≫ L.residualProductProjection D i
  rw [MonObj.one_comp,MonObj.one_comp,Category.assoc]
  change f ≫ L.residualOddIdentityProjection D i = 1
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · exact L.residualEvenIdentity_unitriangular_normal_eq_one D E i he hE f hnormal
  · exact L.residualOddIdentity_unitriangular_normal_eq_one D E i ho hE f hnormal

/-- Whole H0 triviality retains every receiving scheme. -/
theorem residualIdentity_unitriangular_normal_allScheme
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ E) : p ≫ f = 1 := by
  rw [L.residualIdentity_unitriangular_normal_eq_one D E hE f hnormal,MonObj.comp_one]

/-- A mono normal unitriangular subgroup of same H0 is the
unit scheme, with its unit as inverse, not just one geometric point. -/
def residualIdentityUnitriangularNormalSubgroupIso
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f] [Mono f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) where
  hom := CartesianMonoidalCategory.toUnit E
  inv := η[E]
  hom_inv_id := by
    apply (cancel_mono f).mp
    rw [L.residualIdentity_unitriangular_normal_eq_one D E hE f hnormal,
      MonObj.comp_one,Category.id_comp]
  inv_hom_id := Subsingleton.elim _ _

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Smooth ordinary test groups construct their reduced/FT geometry. The
embedding and H0 normal-image hypotheses remain explicit. -/
theorem residualIdentity_smooth_unitriangular_normal_eq_one [Smooth E.hom]
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ L.residualIdentityObject D) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualIdentity_unitriangular_normal_eq_one D E hE f hnormal

end LocalDensityMass.BasedLattice
