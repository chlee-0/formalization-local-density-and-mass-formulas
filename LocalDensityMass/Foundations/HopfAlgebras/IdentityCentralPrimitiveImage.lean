import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryPrimitiveImage
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageScheme
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralFirstPrimitive
import LocalDensityMass.Foundations.Unipotence.IdentityCentralNonreducedWitt

/-! Primitive images of whole closed subgroups of the E.
Nonreduced subgroup geometry is retained;image faithful flatness is not supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryPrimitiveImageAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryPrimitiveImageAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryPrimitiveImageAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance imageGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance imageAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance imageCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance imageSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance imageFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom j] [IsClosedImmersion j.left]

/-- Closed embedding restricts to every whole closed subgroup.
No smooth/reduced/connected subgroup input. -/
theorem identityCentralClosedSubgroupGamma_unitriangular :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ d : ℕ, ∃ f : AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N) ⟶ Unitriangular.object κ d,
      IsClosedImmersion f.left ∧ (letI := Unitriangular.groupObject κ d; IsMonHom f) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGamma_unitriangular κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc

/-- Nontrivial whole subgroup supplies nonzero primitive via least matrix
gap. This includes infinitesimal groups and does not assume positive dimension. -/
theorem identityCentralClosedSubgroupGamma_exists_nonzero_primitive
    (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧ Bialgebra.IsPrimitiveElem κ r := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGamma_exists_nonzero_primitive κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN

/-- A nontrivial whole closed subgroup constructs its primitive
image group,closed Ga inclusion and factor;finite image when its primitive
is integral. The Ga-branch projection is faithfully flat;finite nonreduced image FF remains open. -/
theorem identityCentralClosedSubgroup_exists_primitive_image (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ (H : Over (NaiveOrthogonal.Base (A := κ))) (gH : GrpObj H),
        letI := gH
        ∃ (q : N ⟶ H) (i : H ⟶ AdditiveGroupScheme.object κ),
          IsMonHom q ∧ IsMonHom i ∧ IsClosedImmersion i.left ∧
          q ≫ i = (ComponentAffine.globalIso N).hom ≫ AffinePrimitiveAdditiveMap.map _ r ∧
          (IsFinite H.hom ∨ ∃ e : H ≅ AdditiveGroupScheme.object κ,
            e.hom = i ∧ IsMonHom e.hom ∧ IsMonHom e.inv ∧
              (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat) ∧
          (∀ (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ N),
            p ≫ q = 1 ↔ p ≫ (ComponentAffine.globalIso N).hom ≫ AffinePrimitiveAdditiveMap.map _ r = 1) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_primitive_image κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN
end LocalDensityMass.BasedLattice
