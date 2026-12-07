import LocalDensityMass.Foundations.LatticeTheory.GeometricClassicalNormalImages
import LocalDensityMass.Geometry.Residual.ResidualIdentityNormalUnipotence

/-! Geometric normal unitriangular subgroup images in the same H0.
The test group and its embedding may be defined only over the closed field.
Universal rational unipotence and reductivity are separate obligations. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ScalarFiber
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The K-affine point test, viewed over k, is the scalar test. -/
def affineScalarTestIso : AffineEtaleReduction.affine (A := k) K ≅
    Over.mk ((AffineEtaleReduction.affine (A := K) K).hom ≫
      GroupFiberNeighborhood.scalarBaseMap (A := k) K) :=
  testMapIso _ _ (by
    change _ = Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ _
    have he : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [he,Spec.map_id,Category.id_comp]
    rfl)

/-- Correct source-TARGET point groups for the true K-fibre, with the k-scalar test retained. This is a group equivalence, not a certificate. -/
def affineBasePointsMulEquiv (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] :
    (AffineEtaleReduction.affine (A := K) K ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) ≃*
      (AffineEtaleReduction.affine (A := k) K ⟶ G) :=
  (testPointsMulEquiv _ G _).trans (preIsoPoints G affineScalarTestIso)
end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance geometricNormalIdentityGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance geometricNormalProductGroup : GrpObj (L.residualProductTarget D) :=
  L.residualProductGroup D
local instance geometricNormalFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance geometricNormalProjectionHom (i : ℕ) : IsMonHom (L.residualOddIdentityProjection D i) :=
  L.residualOddIdentityProjection_isMonHom D i
local instance geometricNormalIdentityHom : IsMonHom (L.residualIdentityInclusion D) :=
  L.residualIdentityInclusion_isMonHom D
variable {K : Type u} [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]

/-- Odd projections kill normal point images of groups defined only over K.
The odd section and faithful surjective quotient-polar comparison are original. -/
theorem residualOddIdentity_geometric_normal_point_image_eq_one
    (i : ℕ) (ho : Odd (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (α : (AffineEtaleReduction.affine (A := K) K ⟶ E) →*
      (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D))
    (hn : α.range.Normal) : ∀ p, α p ≫ L.residualOddIdentityProjection D i = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let B := Quadratic.quotientPolar Q r hr
  let γ := GroupSchemeKernel.pointHom (L.residualOddIdentityProjection D i)
    (AffineEtaleReduction.affine (A := κ) K)
  let β := L.residualReducedOddPolarHom D i ho r hQr hr
  have hs : Function.Surjective (β.comp γ) :=
    (L.residualReducedOddPolarHom_surjective D i ho r hQr hr).comp
      (L.residualOddIdentityProjection_points_surjective D i ho _)
  have hnormal : ((β.comp γ).comp α).range.Normal := by
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map hn _ hs
  letI := hnormal
  have hp := Quadratic.geometric_symplectic_normal_image_eq_one (k := κ) E hE B
    (Quadratic.quotientPolar_isAlt Q r hr)
    (Quadratic.quotientPolar_nondegenerate Q r hr (L.residualPolarKernel_eq_line D i ho r hQr hr))
    ((β.comp γ).comp α)
  intro p
  exact (L.residualReducedOddPolarHom_injective D i ho r hQr hr)
    ((hp p).trans (map_one β).symm)

/-- Even projections use only two-symmetry actors in the H0 receiving
range, including rank two and zero. No full-factor normality is substituted. -/
theorem residualEvenIdentity_geometric_normal_point_image_eq_one
    (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (α : (AffineEtaleReduction.affine (A := K) K ⟶ E) →*
      (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D))
    (hn : α.range.Normal) : ∀ p, α p ≫ L.residualOddIdentityProjection D i = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let β := L.residualIdentityOrthogonalHom D i K
  let ρ := β.comp α
  have hactors : ∀ g ∈ Quadratic.quadraticEvenSymmetrySubgroup Q,
      ∀ x ∈ ρ.range, g*x*g⁻¹ ∈ ρ.range := by
    intro g hg x hx
    exact StableNormalImage.range_conj_comp α β hn g
      (L.residualIdentityOrthogonalHom_even_range D i K hg) x hx
  have hp := Quadratic.geometric_orthogonal_even_normal_image_eq_one (k := κ) E hE Q
    (L.residualEvenPolar_nondegenerate D (K := K) i he) ρ hactors
  intro p
  exact (L.residualReducedOrthogonalMulEquiv D i K).injective
    ((hp p).trans (L.residualReducedOrthogonalMulEquiv D i K).map_one.symm)

/-- Every normal geometric unitriangular point image in same H0 is
trivial. E and its embedding need no residue field model. -/
theorem residualIdentity_geometric_normal_point_image_eq_one
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (α : (AffineEtaleReduction.affine (A := K) K ⟶ E) →*
      (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D))
    (hn : α.range.Normal) : ∀ p, α p = 1 := by
  intro p
  let j := L.residualIdentityInclusion D
  letI := L.residualIdentityInclusion_closed D
  letI : Mono j := Over.mono_of_mono_left j
  apply (cancel_mono j).mp
  apply (L.residualProductPointsMulEquiv D (AffineEtaleReduction.affine (A := κ) K)).injective
  funext i
  letI := L.residualProductProjection_isMonHom D i
  change (α p ≫ L.residualIdentityInclusion D) ≫ L.residualProductProjection D i =
    (1 ≫ L.residualIdentityInclusion D) ≫ L.residualProductProjection D i
  rw [MonObj.one_comp,MonObj.one_comp,Category.assoc]
  change α p ≫ L.residualOddIdentityProjection D i = 1
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · exact L.residualEvenIdentity_geometric_normal_point_image_eq_one D E i he hE α hn p
  · exact L.residualOddIdentity_geometric_normal_point_image_eq_one D E i ho hE α hn p

variable [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

/-- A reduced affine FT geometric test group with a closed unitriangular
group embedding has whole trivial normal morphism into the true H0 fibre.
The test group is defined over K itself. No descent of E is assumed. -/
theorem residualIdentity_geometric_unitriangular_normal_eq_one
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    f = 1 := by
  let T := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.residualIdentityObject D)
  let e := ScalarFiber.affineBasePointsMulEquiv (K := K) (L.residualIdentityObject D)
  let α := e.toMonoidHom.comp (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K))
  have hnormal : α.range.Normal := by
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map hn e.toMonoidHom e.surjective
  have hp := L.residualIdentity_geometric_normal_point_image_eq_one D E hE α hnormal
  letI : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
  letI : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
  letI : IsAffine T.left := (GeometricComponentModel.field_geometry (K := K) (L.residualIdentityObject D)).1
  apply AffineGeometricFinite.reduced_maps_ext_closed
  intro p
  have h : p ≫ f = 1 := e.injective ((hp p).trans e.map_one.symm)
  exact h.trans (MonObj.comp_one p).symm

/-- Whole geometric triviality gives every receiving scheme, including
nonreduced tests. This is stronger than geometric pointwise triviality. -/
theorem residualIdentity_geometric_unitriangular_normal_allScheme
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ E) : p ≫ f = 1 := by
  rw [L.residualIdentity_geometric_unitriangular_normal_eq_one D E hE f hn,MonObj.comp_one]
/-- A mono geometric normal unitriangular subgroup is the unit scheme;
its inverse is the same group unit, with no reduced-point substitution. -/
def residualIdentityGeometricUnitriangularNormalSubgroupIso
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f] [Mono f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) where
  hom := CartesianMonoidalCategory.toUnit E
  inv := η[E]
  hom_inv_id := by
    apply (cancel_mono f).mp
    rw [L.residualIdentity_geometric_unitriangular_normal_eq_one D E hE f hn,
      MonObj.comp_one,Category.id_comp]
  inv_hom_id := Subsingleton.elim _ _

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- A geometric Smooth test group supplies its OWN FT/reducedness internally.
The embedding and normal image remain explicit ordinary hypotheses. -/
theorem residualIdentity_geometric_smooth_unitriangular_normal_eq_one [Smooth E.hom]
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualIdentityObject D)) [IsMonHom f]
    (hn : (GroupSchemeKernel.pointHom f (AffineEtaleReduction.affine (A := K) K)).range.Normal) :
    f = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualIdentity_geometric_unitriangular_normal_eq_one D E hE f hn
end LocalDensityMass.BasedLattice
