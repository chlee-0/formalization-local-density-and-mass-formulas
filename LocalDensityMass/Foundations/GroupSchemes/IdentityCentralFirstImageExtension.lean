import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstImageExtension
import LocalDensityMass.Foundations.Unipotence.AffineExtensionWitt
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IdentityCentralFirstImageGraph
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityCentralFirstImageKernel
import LocalDensityMass.Foundations.Unipotence.IdentityCentralNonreducedWitt

/-! first-image quotient constructs its whole unit fibre,
explicit kernel iso and scalar TOP data for every character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance extensionFirstImageExtensionAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance extensionFirstImageExtensionAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance extensionFirstImageExtensionAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance firstImageExtensionGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance firstImageExtensionAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance firstImageExtensionFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance firstImageExtensionComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageExtensionGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance firstImageExtensionWitt : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ

/-- Milne14.48 connection on the same closed subgroup:every character of its first-image whole kernel extends as a group character.
No primitive,image,kernel,FF,cocycle,extension,Witt map or retraction certificate.
No Reduced/Smooth/connected/positive dimension premise on N or its kernel. -/
theorem identityCentralClosedSubgroup_exists_first_image_character_extension (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (affine (A := κ) (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r = 1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
      ∃ hq : IsMonHom q,
      letI := hq
      letI := GroupSchemeKernel.groupObject q
      ∀ (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ],
        ∃ χ : N ⟶ AdditiveGroupScheme.object κ,
          IsMonHom χ ∧ GroupSchemeKernel.inclusion q ≫ χ = φ := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_first_image_character_extension κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN
end LocalDensityMass.BasedLattice
