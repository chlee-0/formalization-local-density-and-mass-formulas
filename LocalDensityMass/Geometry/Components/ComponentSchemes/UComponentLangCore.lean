import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth
import LocalDensityMass.Geometry.Components.RationalDescent.RationalComponentTranslation
import LocalDensityMass.Geometry.Kernel.IdentityComponent.FiniteFieldLangLiftingCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentTorsor

/-! Direct Lang correction on same U-circ component torsors. The ambient
residual map is not used to choose representatives. Their unit value is normalized. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance directUComponentLangUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance directUComponentLangPiGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm
local instance directUComponentLangU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance schemeDirectUComponentLangU0Group : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.reducedKernelIdentityRing D m hm)) :=
  L.reducedKernelIdentityGroup D m hm
local instance directUComponentLangProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  L.reducedKernelComponentProjection_isMonHom D m hm
local instance directUComponentLangInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance directUComponentLangUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance directUComponentLangUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance directUComponentLangPiAffine : IsAffine (L.reducedKernelComponentInvariantScheme D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance directUComponentLangPiFinite : IsFinite (L.reducedKernelComponentInvariantScheme D m hm).hom :=
  (L.reducedKernelComponentInvariantScheme_geometry D m hm).1

local instance directUComponentLangInclusionMono : Mono (L.reducedKernelIdentityInclusion D m hm) := by
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  exact Over.mono_of_mono_left _

/-- U-circ closure tensor is connected in the precise right carrier
used by Lang,through the whole tensor commutation equivalence. -/
theorem uComponentIdentityRightClosure_connected :
    ConnectedSpace (PrimeSpectrum
      (L.reducedKernelIdentityRing D m hm ⊗[κ] AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ)
      (L.reducedKernelIdentityRing D m hm ⊗[κ] AlgebraicClosure κ) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.reducedKernelIdentity_geometricallyConnected D m hm
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.commRight κ (AlgebraicClosure κ)
      (L.reducedKernelIdentityRing D m hm)).toRingEquiv
  exact e.surjective.connectedSpace e.continuous

/-- Lang on same U-circ is geometrically surjective. Its
Smoothness and connected closure are derived. No Lang certificate is supplied. -/
theorem uComponentIdentityLang_surjective :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.reducedKernelIdentityObject D m hm =>
        p ≫ FiniteFieldScheme.lang κ (L.reducedKernelIdentityRing D m hm)) := by
  letI : Algebra.Smooth κ (L.reducedKernelIdentityRing D m hm) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (L.reducedKernelIdentity_smooth D m hm))
  letI := L.uComponentIdentityRightClosure_connected D m hm
  exact FiniteFieldLangLift.lang_field_surjective _

/-- Direct Lang correction in the same U→pi0(U) fibre. The whole
identity kernel is U-circ. No ambient residual correction or point section input. -/
theorem uComponent_lang_rational_surjective : Function.Surjective
    (fun p : AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualReducedKernelObject D m hm =>
      p ≫ L.reducedKernelComponentProjection D m hm) := by
  letI : Surjective (L.reducedKernelComponentProjection D m hm).left :=
    L.reducedKernelComponentProjection_surjective D m hm
  let i : AffineEtaleReduction.affine (A := κ) (L.reducedKernelIdentityRing D m hm) ⟶
      L.residualReducedKernelObject D m hm := L.reducedKernelIdentityInclusion D m hm
  letI : IsMonHom i := L.reducedKernelIdentityInclusion_isMonHom D m hm
  apply FiniteFieldLangLift.rational_surjective_over
    (T := L.reducedKernelIdentityRing D m hm)
    (L.reducedKernelComponentProjection D m hm) i
    (L.reducedKernelIdentityInclusion_identity D m hm)
  · intro p hp
    obtain ⟨v,hv,_⟩ := L.reducedKernelIdentity_allScheme_factor D m hm _ p hp
    exact ⟨v,hv⟩
  · exact L.uComponentIdentityLang_surjective D m hm

/-- Representatives are chosen AFTER direct Lang, and the identity component
uses the group unit. No multiplication law on the family is asserted. -/
def uComponentLangRepresentative
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶ L.residualReducedKernelObject D m hm := by
  classical
  exact if a = 1 then 1 else (ConnectedOpenGroupImage.baseIso (k := κ)).inv ≫
    (L.uComponent_lang_rational_surjective D m hm
      ((ConnectedOpenGroupImage.baseIso (k := κ)).hom ≫ a)).choose

theorem uComponentLangRepresentative_component
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    L.uComponentLangRepresentative D m hm a ≫
      L.reducedKernelComponentProjection D m hm = a := by
  classical
  by_cases h : a = 1
  · rw [uComponentLangRepresentative,if_pos h,MonObj.one_comp,h]
  · have hx : (L.uComponent_lang_rational_surjective D m hm
        ((ConnectedOpenGroupImage.baseIso (k := κ)).hom ≫ a)).choose ≫
          L.reducedKernelComponentProjection D m hm =
            (ConnectedOpenGroupImage.baseIso (k := κ)).hom ≫ a :=
      (L.uComponent_lang_rational_surjective D m hm
        ((ConnectedOpenGroupImage.baseIso (k := κ)).hom ≫ a)).choose_spec
    rw [uComponentLangRepresentative,if_neg h,Category.assoc,hx,Iso.inv_hom_id_assoc]

theorem uComponentLangRepresentative_one :
    L.uComponentLangRepresentative D m hm 1 = 1 := by
  classical
  rw [uComponentLangRepresentative,if_pos rfl]

/-- A rational point on every same component fibre,derived
from direct Lang. This is a point of the fibre, not merely an ambient label. -/
def uComponentFibreLangPoint
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶ L.uComponentFibre D m hm a :=
  pullback.lift (L.uComponentLangRepresentative D m hm a) (𝟙 _)
    (by rw [L.uComponentLangRepresentative_component,Category.id_comp])

theorem uComponentFibreLangPoint_inclusion
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    L.uComponentFibreLangPoint D m hm a ≫
      pullback.fst (L.reducedKernelComponentProjection D m hm) a =
        L.uComponentLangRepresentative D m hm a := pullback.lift_fst _ _ _

/-- Direct-Lang normalized representatives give the current manuscript's left translation U-circ≅U_a, with no multiplication constraint on representatives. -/
def uComponentLangTranslateIso
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    L.reducedKernelIdentityObject D m hm ≅ L.uComponentFibre D m hm a :=
  RationalComponentTranslation.isoOfComponent _ _
    (L.reducedKernelIdentityInclusion_identity D m hm)
    (L.reducedKernelIdentity_allScheme_factor D m hm)
    (L.uComponentLangRepresentative D m hm a) a
    (L.uComponentLangRepresentative_component D m hm a)

theorem uComponentLangTranslateIso_hom
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentLangTranslateIso D m hm a).hom ≫
        pullback.fst (L.reducedKernelComponentProjection D m hm) a =
      (toUnit (L.reducedKernelIdentityObject D m hm) ≫
        L.uComponentLangRepresentative D m hm a) * L.reducedKernelIdentityInclusion D m hm :=
  RationalComponentTranslation.isoOfComponent_hom_inclusion _ _ _ _ _ _ _

theorem uComponentLangTranslateIso_inv
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentLangTranslateIso D m hm a).inv ≫ L.reducedKernelIdentityInclusion D m hm =
      (toUnit (L.uComponentFibre D m hm a) ≫ L.uComponentLangRepresentative D m hm a)⁻¹ *
        pullback.fst (L.reducedKernelComponentProjection D m hm) a :=
  RationalComponentTranslation.isoOfComponent_inv_inclusion _ _ _ _ _ _ _

end LocalDensityMass.BasedLattice
