import LocalDensityMass.Geometry.Residual.SymplecticNormalFixedSpace
import LocalDensityMass.Geometry.Kernel.Quotients.ResidualKernelQuotient
import LocalDensityMass.Geometry.Residual.ResidualProductSmoothDescent
import LocalDensityMass.Geometry.Kernel.IdentityComponent.GroupKernelGlobalDimension
import LocalDensityMass.Geometry.Smoothening.FiniteFieldReducedGroupSmooth

/-! Restrict the residual product map to the identity groups.
The whole G0-to-H0 unit kernel remains intact, before any reduction. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance f07IdentityRestrictionGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance f07IdentityRestrictionHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance f07IdentityRestrictionPhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) := L.identityResidualMapToIdentity_isMonHom D m hm

/-- The restriction is smooth through its open inclusions. -/
theorem identityResidualMapToIdentity_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Smooth (L.identityResidualMapToIdentity D m hm).left := by
  let f := L.identityResidualMapToIdentity D m hm
  let j := L.residualIdentityInclusion D
  letI : IsOpenImmersion j.left := L.residualIdentityInclusion_open D
  letI : IsOpenImmersion (L.identityKernelInclusion D m).left := L.identityKernelInclusion_open D m
  letI : Smooth (L.residualProductMap D m hm).left :=
    L.residualProduct_smooth_of_smoothness D m hm (AlgebraicClosure κ) Smoothness
  have hs : Smooth (f.left ≫ j.left) := by
    change Smooth ((f ≫ j).left)
    rw [identityResidualMapToIdentity_triangle]
    change Smooth ((L.identityKernelInclusion D m).left ≫ (L.residualProductMap D m hm).left)
    infer_instance
  have hp : IsPullback (𝟙 (L.identityKernelObject D m).left) f.left
      (f.left ≫ j.left) j.left :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) hp hs

/-- Smoothness of the whole restricted-map unit kernel. -/
theorem residualIdentityWholeKernel_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Smooth (L.residualIdentityKernelObject D m hm).hom := by
  let f := L.identityResidualMapToIdentity D m hm
  have hs : Smooth (GroupSchemeKernel.baseProjection f).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (GroupSchemeKernel.scheme_isPullback f)
      (L.identityResidualMapToIdentity_smooth_of_smoothness D m hm Smoothness)
  letI := hs
  have he : (GroupSchemeKernel.baseProjection f).left ≫
      (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom =
      (GroupSchemeKernel.object f).hom := (GroupSchemeKernel.baseProjection f).w
  haveI : Smooth (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom := by
    change Smooth (𝟙 (NaiveOrthogonal.Base (A := κ)))
    infer_instance
  change Smooth (GroupSchemeKernel.object f).hom
  rw [← he]
  infer_instance

/-- Whole-kernel dimension addition precedes reduction or component equality. -/
theorem residualIdentityWholeKernel_dimension_add_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    topologicalKrullDim (L.identityKernelObject D m).left =
      topologicalKrullDim (L.residualIdentityObject D).left +
      topologicalKrullDim (L.residualIdentityKernelObject D m hm).left := by
  letI : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
  letI : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
    letI := L.identityKernelProjection_smooth D m hm
    infer_instance
  letI : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
  letI := L.identityResidualMapToIdentity_smooth_of_smoothness D m hm Smoothness
  exact GroupSchemeKernel.dimension_add (L.identityResidualMapToIdentity D m hm) inferInstance

/-- Faithfully flat whole-coordinate comparison from Smooth P gives
reducedness of the whole Q-kernel, without replacing it by its reduction. -/
theorem quotientWholeKernel_reduced_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    IsReduced (L.quotientResidualIdentityKernelObject D m hm).left := by
  let P := L.residualIdentityKernelObject D m hm
  let K := L.quotientResidualIdentityKernelObject D m hm
  let c := L.residualIdentityKernelComparison D m hm
  letI : IsAffine P.left := (L.residualIdentityKernel_geometry D m hm).1
  letI : IsAffine K.left := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI : Smooth P.hom := L.residualIdentityWholeKernel_smooth_of_smoothness D m hm Smoothness
  letI : IsReduced P.left := AffineReducedField.smooth_reduced P
  let R := NaiveOrthogonal.globalRing K
  let S := NaiveOrthogonal.globalRing P
  let φ := NaiveOrthogonal.globalPullback c
  letI : _root_.IsReduced S := inferInstance
  letI : Algebra R S := φ.toRingHom.toAlgebra
  have hff := L.residualIdentityKernelComparison_faithfullyFlat D m hm
  change (algebraMap R S).FaithfullyFlat at hff
  letI : Module.FaithfullyFlat R S := (RingHom.faithfullyFlat_algebraMap_iff).mp hff
  have hi : Function.Injective φ.toRingHom := FaithfulSMul.algebraMap_injective R S
  letI : _root_.IsReduced R := isReduced_of_injective φ.toRingHom hi
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := κ) R)) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso K)).hom

/-- The whole Q-kernel is Smooth over the finite perfect residue
field, using its reduced affine group geometry. No finite-etale certificate. -/
theorem quotientWholeKernel_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Smooth (L.quotientResidualIdentityKernelObject D m hm).hom := by
  let K := L.quotientResidualIdentityKernelObject D m hm
  letI : GrpObj K := L.quotientResidualIdentityKernelGroup D m hm
  letI : IsAffine K.left := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI : LocallyOfFiniteType K.hom := (L.quotientResidualIdentityKernel_geometry D m hm).2
  letI : IsReduced K.left := L.quotientWholeKernel_reduced_of_smoothness D m hm Smoothness
  exact FiniteFieldReducedGroupSmooth.smooth K

end LocalDensityMass.BasedLattice
