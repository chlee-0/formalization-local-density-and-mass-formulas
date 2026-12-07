import LocalDensityMass.Foundations.GroupCentres.AffineCenterScalar
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic
import LocalDensityMass.Foundations.GroupCentres.IdentityCenterGroup
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints
import LocalDensityMass.Foundations.GroupCentres.GeometricCenterFactor

/-! The identity group after scalar extension, with its whole-centre commutator factor from geometric second-centrality. A comparison
to scalar extension of the centre, and centre dimension,remain separate. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance geometricCenterGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance geometricCenterAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance geometricCenterCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _
local instance geometricCenterReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm
local instance geometricCenterFinite : LocallyOfFiniteType
    (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance
local instance geometricCenterRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) :=
  ComponentAffine.globalFiniteType _
variable (K : Type u) [Field K] [Algebra κ K]

/-- Whole left scalar tensor of the same Gamma ring. -/
abbrev identityGeometricCoordinateRing :=
  K ⊗[κ] NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)

def identityGeometricCoordinateObject : Over (NaiveOrthogonal.Base (A := K)) :=
  AffineCenter.geometricCoordinateObject (L.reducedKernelIdentityObject D m hm) K

/-- Group inherited from the categorical scalar pullback. -/
def identityGeometricCoordinateGroup : GrpObj (L.identityGeometricCoordinateObject D m hm K) :=
  AffineCenter.geometricCoordinateGroup (L.reducedKernelIdentityObject D m hm) K
local instance geometricCenterScalarGroup : GrpObj (L.identityGeometricCoordinateObject D m hm K) :=
  L.identityGeometricCoordinateGroup D m hm K
local instance geometricCenterLiteralScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.identityGeometricCoordinateRing D m hm K)) :=
  L.identityGeometricCoordinateGroup D m hm K

/-- The underlying scalar pullback of same U⁰, with both Gamma iso maps. -/
def identityGeometricCoordinateIso :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm) ≅ L.identityGeometricCoordinateObject D m hm K :=
  AffineCenter.geometricCoordinateIso (L.reducedKernelIdentityObject D m hm) K

local instance geometricCenterPullbackGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)) := Functor.grpObjObj
local instance geometricCenterPullbackCoordinateGroup : GrpObj
    (GroupFiberNeighborhood.fiberObject (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) K) :=
  GroupFiberNeighborhood.fiberGroup (A := κ) _ K

/-- The same scalar identification preserves both categorical group diagrams. -/
theorem identityGeometricCoordinateIso_isMonHom :
    IsMonHom (L.identityGeometricCoordinateIso D m hm K).hom :=
  AffineCenter.geometricCoordinateIso_isMonHom (L.reducedKernelIdentityObject D m hm) K

/-- Every receiving K-algebra point is the U⁰ point with
both scalar projections, not a replacement group or operation certificate. -/
def identityGeometricCoordinatePoints
    (T : Type u) [CommRing T] [Algebra K T] [Algebra κ T] [IsScalarTower κ K T] :
    (AffineEtaleReduction.affine (A := K) T ⟶ L.identityGeometricCoordinateObject D m hm K) ≃*
      (AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm) :=
  AffineCenter.geometricCoordinatePoints (L.reducedKernelIdentityObject D m hm) K T

/-- Finite-field reducedness supplies the entire scalar ring. -/
theorem identityGeometricCoordinate_reduced :
    IsReduced (L.identityGeometricCoordinateRing D m hm K) :=
  AffineCenter.geometricCoordinate_reduced (L.reducedKernelIdentityObject D m hm) K
local instance geometricCenterScalarReduced : IsReduced (L.identityGeometricCoordinateRing D m hm K) :=
  L.identityGeometricCoordinate_reduced D m hm K
local instance geometricCenterScalarFinite : Algebra.FiniteType K
    (L.identityGeometricCoordinateRing D m hm K) := inferInstance

/-- The whole centre of that scalar group, no radicalization. -/
abbrev identityGeometricCenterObject : Over (NaiveOrthogonal.Base (A := K)) :=
  AffineGroupCenter.object (k := K) (L.identityGeometricCoordinateRing D m hm K)

variable [IsAlgClosed K]

/-- Geometric second-centrality constructs the commutator centre factor
of the same scalar group. No whole-centre factor/certificate is an input. -/
def identityGeometricCommutatorCenterFactor
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ L.identityGeometricCoordinateObject D m hm K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ L.identityGeometricCoordinateObject D m hm K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    L.identityGeometricCoordinateObject D m hm K ⟶ L.identityGeometricCenterObject D m hm K :=
  AffineCenter.geometricCommutatorCenterFactor (L.reducedKernelIdentityObject D m hm) K a h

theorem identityGeometricCommutatorCenterFactor_comp
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ L.identityGeometricCoordinateObject D m hm K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ L.identityGeometricCoordinateObject D m hm K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    L.identityGeometricCommutatorCenterFactor D m hm K a h ≫
      AffineGroupCenter.inclusion (k := K) (L.identityGeometricCoordinateRing D m hm K) =
        GroupCommutatorFamily.family (L.identityGeometricCoordinateObject D m hm K) a :=
  AffineCenter.geometricCommutatorCenterFactor_comp (L.reducedKernelIdentityObject D m hm) K a h

/-- The factor is anchored at the whole centre group unit. -/
theorem identityGeometricCommutatorCenterFactor_unit
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ L.identityGeometricCoordinateObject D m hm K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ L.identityGeometricCoordinateObject D m hm K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    letI := AffineGroupCenter.groupObject (k := K) (L.identityGeometricCoordinateRing D m hm K)
    η[L.identityGeometricCoordinateObject D m hm K] ≫
      L.identityGeometricCommutatorCenterFactor D m hm K a h = 1 :=
  AffineCenter.geometricCommutatorCenterFactor_unit (L.reducedKernelIdentityObject D m hm) K a h

/--  all-scheme centrality,including infinitesimal tests and every further map. -/
theorem identityGeometricCommutator_universallyCentral
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ L.identityGeometricCoordinateObject D m hm K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ L.identityGeometricCoordinateObject D m hm K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q)
    (X Y : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ L.identityGeometricCoordinateObject D m hm K)
    (b : Y ⟶ X) (q : Y ⟶ L.identityGeometricCoordinateObject D m hm K) :
    Commute (b ≫ (p ≫ GroupCommutatorFamily.family (L.identityGeometricCoordinateObject D m hm K) a)) q :=
  AffineCenter.geometricCommutator_universallyCentral (L.reducedKernelIdentityObject D m hm) K a h X Y p b q

end LocalDensityMass.BasedLattice
