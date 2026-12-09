import LocalDensityMass.Geometry.Components.ComponentSchemes.GroupComponentFibreTorsor
import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair

/-! Before applying Lang's theorem, the component fibre is exhibited as an
fppf right U-circ torsor, with both whole inverse comparison maps. No rational
representative, global section, or group splitting is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance componentTorsorUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance componentTorsorPiGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm
local instance componentTorsorProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  L.reducedKernelComponentProjection_isMonHom D m hm
local instance componentTorsorInclusionMono : Mono (L.reducedKernelIdentityInclusion D m hm) := by
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  exact Over.mono_of_mono_left _

local instance componentTorsorU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance componentTorsorU0Hom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm

/-- Literal fibre over a rational component value, BEFORE choosing a U point. -/
abbrev uComponentFibre
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :=
  GroupComponentFibreTorsor.fibre (L.reducedKernelComponentProjection D m hm) a

/-- The right U-circ action on the whole component fibre. -/
def uComponentFibreAction
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    L.uComponentFibre D m hm a ⊗ L.reducedKernelIdentityObject D m hm ⟶
      L.uComponentFibre D m hm a :=
  GroupComponentFibreTorsor.action _ _ (L.reducedKernelIdentityInclusion_identity D m hm) a

theorem uComponentFibreAction_unit
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.uComponentFibre D m hm a) :
    lift p (1 : X ⟶ L.reducedKernelIdentityObject D m hm) ≫
      L.uComponentFibreAction D m hm a = p :=
  GroupComponentFibreTorsor.action_unit _ _ _ a X p

theorem uComponentFibreAction_assoc
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.uComponentFibre D m hm a)
    (v w : X ⟶ L.reducedKernelIdentityObject D m hm) :
    lift (lift p v ≫ L.uComponentFibreAction D m hm a) w ≫
        L.uComponentFibreAction D m hm a =
      lift p (v*w) ≫ L.uComponentFibreAction D m hm a :=
  GroupComponentFibreTorsor.action_assoc _ _ _ a X p v w

/-- (x,u)↦(x,xu) and its whole inverse (x,y)↦(x,x⁻¹y). -/
def uComponentTorsorIso
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    L.uComponentFibre D m hm a ⊗ L.reducedKernelIdentityObject D m hm ≅
      L.uComponentFibre D m hm a ⊗ L.uComponentFibre D m hm a :=
  GroupComponentFibreTorsor.iso _ _ (L.reducedKernelIdentityInclusion_identity D m hm)
    (L.reducedKernelIdentity_allScheme_factor D m hm) a

theorem uComponentTorsorIso_fst
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentTorsorIso D m hm a).hom ≫ fst _ _ = fst _ _ :=
  GroupComponentFibreTorsor.iso_fst _ _ _ _ a

theorem uComponentTorsorIso_snd
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentTorsorIso D m hm a).hom ≫ snd _ _ ≫
        pullback.fst (L.reducedKernelComponentProjection D m hm) a =
      (fst _ _ ≫ pullback.fst (L.reducedKernelComponentProjection D m hm) a) *
        (snd _ _ ≫ L.reducedKernelIdentityInclusion D m hm) :=
  GroupComponentFibreTorsor.toPair_snd_inclusion _ _ _ a

theorem uComponentTorsorIso_inv_difference
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentTorsorIso D m hm a).inv ≫ snd _ _ ≫
        L.reducedKernelIdentityInclusion D m hm =
      (fst _ _ ≫ pullback.fst (L.reducedKernelComponentProjection D m hm) a)⁻¹ *
        (snd _ _ ≫ pullback.fst (L.reducedKernelComponentProjection D m hm) a) :=
  GroupComponentFibreTorsor.iso_inv_difference _ _ _ _ a

/-- No reducedness, affinity, or field hypothesis on the test scheme. -/
theorem uComponent_unique_difference
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ L.residualReducedKernelObject D m hm)
    (h : p ≫ L.reducedKernelComponentProjection D m hm =
      q ≫ L.reducedKernelComponentProjection D m hm) :
    ∃! v : X ⟶ L.reducedKernelIdentityObject D m hm,
      p * (v ≫ L.reducedKernelIdentityInclusion D m hm) = q :=
  GroupComponentFibreTorsor.unique_difference _ _
    (L.reducedKernelIdentity_allScheme_factor D m hm) X p q h

/-- Flatness on same component projection from its coordinate
inclusion. This avoids importing unrelated ambient-component intersections. -/
theorem uComponentProjection_flat :
    Flat (L.reducedKernelComponentProjection D m hm).left := by
  letI : IsAffine (L.residualReducedKernelObject D m hm).left :=
    (L.residualReducedKernel_geometry D m hm).1
  letI : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
    (L.residualReducedKernel_geometry D m hm).2.1
  change Flat ((ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom.left ≫
    Spec.map (CommRingCat.ofHom (ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)).toRingHom))
  haveI : Flat (Spec.map (CommRingCat.ofHom (ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (ComponentGalois.descendedCoordinates_flat _)
  infer_instance

/-- The whole projection is finitely presented, by its source
finite type and noetherian affine target, without a section. -/
theorem uComponentProjection_finitePresentation :
    LocallyOfFinitePresentation (L.reducedKernelComponentProjection D m hm).left := by
  letI : IsAffine (L.residualReducedKernelObject D m hm).left :=
    (L.residualReducedKernel_geometry D m hm).1
  letI : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
    (L.residualReducedKernel_geometry D m hm).2.1
  letI : IsAffine (L.reducedKernelComponentInvariantScheme D m hm).left :=
    inferInstanceAs (IsAffine (Spec _))
  letI : IsFinite (L.reducedKernelComponentInvariantScheme D m hm).hom :=
    (L.reducedKernelComponentInvariantScheme_geometry D m hm).1
  exact AffineGroupFlatNeighborhood.map_finitePresentation _

/-- The fibre covers Spec kappa in the fppf topology BEFORE Lang. -/
theorem uComponentFibre_fppf
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    Flat (pullback.snd (L.reducedKernelComponentProjection D m hm) a).left ∧
      Surjective (pullback.snd (L.reducedKernelComponentProjection D m hm) a).left ∧
      LocallyOfFinitePresentation
        (pullback.snd (L.reducedKernelComponentProjection D m hm) a).left :=
  GroupKernelPair.cover_fppf _ a (L.uComponentProjection_flat D m hm)
    (L.reducedKernelComponentProjection_surjective D m hm)
    (L.uComponentProjection_finitePresentation D m hm)

theorem uComponentTorsorIso_left_inverse
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentTorsorIso D m hm a).hom ≫
      (L.uComponentTorsorIso D m hm a).inv = 𝟙 _ :=
  (L.uComponentTorsorIso D m hm a).hom_inv_id

theorem uComponentTorsorIso_right_inverse
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm) :
    (L.uComponentTorsorIso D m hm a).inv ≫
      (L.uComponentTorsorIso D m hm a).hom = 𝟙 _ :=
  (L.uComponentTorsorIso D m hm a).inv_hom_id

/-- Arbitrary scheme base change retains both comparison maps. -/
def uComponentTorsorBaseChangeIso
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) ⟶
      L.reducedKernelComponentInvariantScheme D m hm)
    {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    (Over.pullback b).obj
        (L.uComponentFibre D m hm a ⊗ L.reducedKernelIdentityObject D m hm) ≅
      (Over.pullback b).obj
        (L.uComponentFibre D m hm a ⊗ L.uComponentFibre D m hm a) :=
  (Over.pullback b).mapIso (L.uComponentTorsorIso D m hm a)
end LocalDensityMass.BasedLattice
