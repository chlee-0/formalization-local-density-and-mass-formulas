import LocalDensityMass.Foundations.Unipotence.AffineExtensionWitt
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstImageGraph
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

local instance firstImageExtensionGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance firstImageExtensionAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance firstImageExtensionFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance firstImageExtensionComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ centralElementaryObject G) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageExtensionGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance firstImageExtensionWitt : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ

/-- Milne14.48 connection on the same constructed closed subgroup:every character of its first-image whole kernel extends as a group character.
No primitive,image,kernel,FF,cocycle,extension,Witt map or retraction certificate.
No Reduced/Smooth/connected/positive dimension premise on N or its kernel. -/
theorem centralClosedSubgroup_exists_first_image_character_extension (hN : (𝟙 N) ≠ 1) :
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
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (affine (A := κ) (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
  obtain ⟨r,hr,hδ,hq,hall⟩ := centralClosedSubgroup_exists_first_image_graph G hG j hN
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  letI : IsMonHom q := hq
  refine ⟨hq,?_⟩
  letI : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
  intro φ hφ
  obtain ⟨hH,t,ht,hn,c,hd,hc,hC,hQ,hp,hi,hk,hpff,hQf,hQs,hQff,hGraph,hRight,hLeft,hUP,hW⟩ := hall φ
  letI : IsCommMonObj (affine (A := κ) B) := hH
  letI : GrpObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  letI : IsCommMonObj (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ) := hC
  letI : IsAffine (affine (A := κ) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI : IsAffine (affine (A := κ) B ⊗ AdditiveGroupScheme.object κ).left :=
    GaGraphQuotientScheme.product_affine
  letI : IsMonHom (GaGraphQuotientScheme.map q t) := hQ
  letI : IsMonHom (fst (affine (A := κ) B) (AdditiveGroupScheme.object κ)) := hp
  letI : IsMonHom (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) := hi
  letI : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ
  obtain ⟨w,hw,hwtriangle⟩ := AffineExtensionWitt.primitive (NaiveOrthogonal.globalRing N) r hδ
    (fst (affine (A := κ) B) (AdditiveGroupScheme.object κ))
    (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) hk hpff
  letI : IsMonHom w := hw
  obtain ⟨g,hg,hrg⟩ := centralClosedSubgroupGaQuotient_Witt_retract G j
    (GaGraphQuotientScheme.map q t) hQff (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) w hwtriangle
  letI : IsMonHom g := hg
  exact NonreducedProductQuotientWitt.extend_of_retract (GaGraphQuotientScheme.map q t)
    (GroupSchemeKernel.inclusion q) φ (SchemeCocycleGroup.inclusion (H := affine (A := κ) B)) g hrg hLeft
end LocalDensityMass.AffineCenter
