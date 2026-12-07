import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstImageGraph
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineFirstImageGraph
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
local instance extensionFirstImageGraphAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance extensionFirstImageGraphAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance extensionFirstImageGraphAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance firstImageGraphGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance firstImageGraphAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance firstImageGraphFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance firstImageGraphComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageGraphGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance firstImageGraphWitt : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ

/-- First quotient and every whole-kernel character construct
bottom group/graph quotient/whole lower Ga kernel/FF and both triangles.
Every bottom Witt map has zero first coordinate and unique Ga factor.
No primitive,TOP quotient,kernel,scalar,FF,cocycle,extension or Witt certificate. -/
theorem identityCentralClosedSubgroup_exists_first_image_graph (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (affine (A := κ) (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r = 1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
      ∃ hq : IsMonHom q,
      letI := hq
      letI := GroupSchemeKernel.groupObject q
      ∀ (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ],
        ∃ hH : IsCommMonObj (affine (A := κ) B),
          letI := hH
          ∃ t : N ⟶ AdditiveGroupScheme.object κ,
            η[N] ≫ t = η[AdditiveGroupScheme.object κ] ∧ GroupSchemeKernel.inclusion q ≫ t = φ ∧
            ∃ c : affine (A := κ) B ⊗ affine (A := κ) B ⟶ AdditiveGroupScheme.object κ,
              (q ⊗ₘ q) ≫ c = KernelCharacterMultiplicationDefect.map t ∧
              ∃ hc : SchemeAdditiveCocycle.Normalized c,
                letI : GrpObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := SchemeCocycleGroup.groupObject c hc
                letI : MonObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := (SchemeCocycleGroup.groupObject c hc).toMonObj
                IsCommMonObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) ∧
                  IsMonHom (GaGraphQuotientScheme.map q t) ∧
                  IsMonHom (fst (affine (A := κ) B) (AdditiveGroupScheme.object κ)) ∧
                  IsMonHom (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) ∧
                  IsPullback (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) (toUnit _)
                    (fst (affine (A := κ) B) (AdditiveGroupScheme.object κ)) η[affine (A := κ) B] ∧
                  (NaiveOrthogonal.globalPullback (fst (affine (A := κ) B) (AdditiveGroupScheme.object κ))).toRingHom.FaithfullyFlat ∧
                  Flat (GaGraphQuotientScheme.map q t).left ∧ Surjective (GaGraphQuotientScheme.map q t).left ∧
                  (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map q t)).toRingHom.FaithfullyFlat ∧
                  IsPullback (GaGraphPushout.graph (GroupSchemeKernel.inclusion q) φ) (toUnit _)
                    (GaGraphQuotientScheme.map q t) η[affine (A := κ) B ⊗ AdditiveGroupScheme.object κ] ∧
                  ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map q t =
                    SchemeCocycleGroup.inclusion (H := affine (A := κ) B) ∧
                  GroupSchemeKernel.inclusion q ≫ ProductQuotientWittFactor.left ≫ GaGraphQuotientScheme.map q t =
                    φ ≫ SchemeCocycleGroup.inclusion (H := affine (A := κ) B) ∧
                  AffineGraphPushout.Universal (GroupSchemeKernel.inclusion q) φ (GaGraphQuotientScheme.map q t) ∧
                  ∀ (w : affine (A := κ) B ⊗ AdditiveGroupScheme.object κ ⟶ WittTwo.object κ) [IsMonHom w],
                    (WittTwo.schemePointsMulEquiv κ (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) w).first = 0 ∧
                      ∃! g : affine (A := κ) B ⊗ AdditiveGroupScheme.object κ ⟶ AdditiveGroupScheme.object κ,
                        IsMonHom g ∧ g ≫ WittTwo.inclusion κ = w := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_first_image_graph κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN
end LocalDensityMass.BasedLattice
