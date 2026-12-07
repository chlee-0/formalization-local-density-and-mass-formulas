import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineFirstImageGraph
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineCenterElementaryFirstImageKernel
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryNonreducedWitt

/-! first-image quotient constructs its whole unit fibre,
explicit kernel iso and scalar TOP data for every character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance firstImageGraphGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance firstImageGraphAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance firstImageGraphFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance firstImageGraphComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ centralElementaryObject G) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageGraphGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance firstImageGraphWitt : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ

/-- First quotient and every whole-kernel character construct
bottom group/graph quotient/whole lower Ga kernel/FF and both triangles.
Every bottom Witt map has zero first coordinate and unique Ga factor.
No primitive,TOP quotient,kernel,scalar,FF,cocycle,extension or Witt certificate. -/
theorem centralClosedSubgroup_exists_first_image_graph (hN : (𝟙 N) ≠ 1) :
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
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (affine (A := κ) (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
  letI : IsCommMonObj N := centralClosedSubgroup_isCommMonObj G j
  obtain ⟨r,hr,hδ,hq,hcoord,hf,hs,hff⟩ :=
    centralClosedSubgroup_exists_first_image_faithfullyFlat G hG j hN
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  letI : IsMonHom q := hq
  refine ⟨hq,?_⟩
  letI : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
  intro φ hφ
  obtain ⟨hH,t,ht,hn,c,hd,hc,hC,hQ,hp,hi,hk,hpff,hQf,hQs,hQff,hGraph,hRight,hLeft,hUP⟩ :=
    AffineFirstImageGraph.exists_groupExtension B q hff φ
  letI : IsCommMonObj (affine (A := κ) B) := hH
  refine ⟨hH,t,ht,hn,c,hd,hc,?_⟩
  letI : GrpObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  letI : IsMonHom (GaGraphQuotientScheme.map q t) := hQ
  refine ⟨hC,hQ,hp,hi,hk,hpff,hQf,hQs,hQff,hGraph,hRight,hLeft,hUP,?_⟩
  intro w hw
  exact ⟨centralClosedSubgroupGaQuotient_Witt_first_zero G j
      (GaGraphQuotientScheme.map q t) hQff w,
    centralClosedSubgroupGaQuotient_Witt_factor G j
      (GaGraphQuotientScheme.map q t) hQff w⟩
end LocalDensityMass.AffineCenter
