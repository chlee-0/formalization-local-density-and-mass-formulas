import LocalDensityMass.Foundations.Representations.AffineFiniteCoordinateAction
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinatePointEquiv
import LocalDensityMass.Geometry.Kernel.Unipotence.ResidualUnipotentRepresentations

/-! The same reduced kernel supplies its finite coordinate
coaction and faithful scalar-natural representations on every algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineCoordinateModel
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] (E : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]


attribute [local instance] coordinateGroup coordinateFinite

/-- One finite coordinate submodule over k, shared by all receiving algebras. -/
abbrev space : Submodule k (NaiveOrthogonal.globalRing E) :=
  AffineFiniteCoordinate.carrier (k := k) (NaiveOrthogonal.globalRing E)

theorem space_finite : Module.Finite k (space k E) :=
  AffineFiniteCoordinate.carrier_finite (k := k) (NaiveOrthogonal.globalRing E)

/-- Entire comultiplication restricts to this same finite carrier. -/
def coaction : space k E →ₗ[k] space k E ⊗[k] NaiveOrthogonal.globalRing E :=
  AffineFiniteCoordinate.coaction (k := k) (NaiveOrthogonal.globalRing E)

theorem coaction_spec (v : space k E) :
    TensorProduct.map (space k E).subtype LinearMap.id (coaction k E v) =
      AffineEtaleReduction.comultiplication (A := k) (NaiveOrthogonal.globalRing E) v.val :=
  AffineFiniteCoordinate.coaction_spec (k := k) (NaiveOrthogonal.globalRing E) v

/-- Unit law on the same finite coaction. -/
theorem coaction_counit (v : space k E) :
    FiniteCoordinateSubcomodule.slice
      (AffineEtaleReduction.counit (A := k) (NaiveOrthogonal.globalRing E)).toLinearMap
      (coaction k E v) = v :=
  AffineFiniteCoordinate.coaction_counit (k := k) (NaiveOrthogonal.globalRing E) v

/-- Entire tensor associator law on the same finite coordinate coaction. -/
theorem coaction_coassoc (v : space k E) :
    TensorProduct.map (coaction k E) LinearMap.id (coaction k E v) =
      (TensorProduct.assoc k (space k E) (NaiveOrthogonal.globalRing E)
        (NaiveOrthogonal.globalRing E)).symm
        (TensorProduct.map LinearMap.id
          (AffineEtaleReduction.comultiplication (A := k) (NaiveOrthogonal.globalRing E)).toLinearMap
          (coaction k E v)) :=
  AffineFiniteCoordinate.coaction_coassoc (k := k) (NaiveOrthogonal.globalRing E) v

variable (T : Type u) [CommRing T] [Algebra k T]

/-- Same finite coordinate carrier gives a group representation over every algebra. -/
def representation : (AffineEtaleReduction.affine (A := k) T ⟶ E) →*
    Module.End T (T ⊗[k] space k E) :=
  (AffineFiniteCoordinate.representation (k := k) (NaiveOrthogonal.globalRing E) T).comp
    (pointCoordinates k E T).toMonoidHom

theorem representation_injective : Function.Injective (representation k E T) :=
  (AffineFiniteCoordinate.representation_injective (k := k) (NaiveOrthogonal.globalRing E) T).comp
    (pointCoordinates k E T).injective

variable {S : Type u} [CommRing S] [Algebra k S]
/-- Entire point and coefficient scalar square, for arbitrary receiving rings. -/
theorem representation_natural (f : T →ₐ[k] S)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (z : T ⊗[k] space k E) :
    ScalarExtension.map f (representation k E T p z) =
      representation k E S (AffineEtaleReduction.affineMap f ≫ p) (ScalarExtension.map f z) := by
  have he : pointCoordinates k E S (AffineEtaleReduction.affineMap f ≫ p) =
      AffineEtaleReduction.pointsMap (NaiveOrthogonal.globalRing E) f (pointCoordinates k E T p) := by
    change (AffineEtaleReduction.affineMap f ≫ p) ≫ (ComponentAffine.globalIso E).hom =
      AffineEtaleReduction.affineMap f ≫ (p ≫ (ComponentAffine.globalIso E).hom)
    exact Category.assoc _ _ _
  change ScalarExtension.map f
    (AffineFiniteCoordinate.action (NaiveOrthogonal.globalRing E) T (pointCoordinates k E T p) z) =
    AffineFiniteCoordinate.action (NaiveOrthogonal.globalRing E) S
      (pointCoordinates k E S (AffineEtaleReduction.affineMap f ≫ p)) (ScalarExtension.map f z)
  rw [he]
  exact AffineFiniteCoordinate.action_natural _ _ f _ z
end LocalDensityMass.AffineCoordinateModel

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance coordinateSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance coordinateSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance coordinateSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance coordinateSourceAffineGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))) :=
  AffineCoordinateModel.coordinateGroup κ (L.residualReducedKernelObject D m hm)

/-- Finite U-coordinate subspace, over same kappa. -/
abbrev reducedKernelCoordinateSpace :
    Submodule κ (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
  AffineCoordinateModel.space κ (L.residualReducedKernelObject D m hm)

theorem reducedKernelCoordinateSpace_finite : Module.Finite κ (L.reducedKernelCoordinateSpace D m hm) :=
  AffineCoordinateModel.space_finite κ (L.residualReducedKernelObject D m hm)

/-- Same U constructs its finite coaction with all coefficients. -/
def reducedKernelCoordinateCoaction : L.reducedKernelCoordinateSpace D m hm →ₗ[κ]
    L.reducedKernelCoordinateSpace D m hm ⊗[κ]
      NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm) :=
  AffineCoordinateModel.coaction κ (L.residualReducedKernelObject D m hm)

theorem reducedKernelCoordinateCoaction_spec (v : L.reducedKernelCoordinateSpace D m hm) :
    TensorProduct.map (L.reducedKernelCoordinateSpace D m hm).subtype LinearMap.id
      (L.reducedKernelCoordinateCoaction D m hm v) =
      AffineEtaleReduction.comultiplication (A := κ)
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) v.val :=
  AffineCoordinateModel.coaction_spec κ (L.residualReducedKernelObject D m hm) v

variable (T : Type u) [CommRing T] [Algebra κ T]
/-- Faithful U-point action on scalar extensions of ONE finite space. -/
def reducedKernelCoordinateRepresentation :
    (AffineEtaleReduction.affine (A := κ) T ⟶ L.residualReducedKernelObject D m hm) →*
      Module.End T (T ⊗[κ] L.reducedKernelCoordinateSpace D m hm) :=
  AffineCoordinateModel.representation κ (L.residualReducedKernelObject D m hm) T

theorem reducedKernelCoordinateRepresentation_injective :
    Function.Injective (L.reducedKernelCoordinateRepresentation D m hm T) :=
  AffineCoordinateModel.representation_injective κ (L.residualReducedKernelObject D m hm) T

variable {S : Type u} [CommRing S] [Algebra κ S]
/-- Entire action square for arbitrary scalar maps/nonreduced/zero receiving algebras. -/
theorem reducedKernelCoordinateRepresentation_natural (f : T →ₐ[κ] S)
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.residualReducedKernelObject D m hm)
    (z : T ⊗[κ] L.reducedKernelCoordinateSpace D m hm) :
    ScalarExtension.map f (L.reducedKernelCoordinateRepresentation D m hm T p z) =
      L.reducedKernelCoordinateRepresentation D m hm S
        (AffineEtaleReduction.affineMap f ≫ p) (ScalarExtension.map f z) :=
  AffineCoordinateModel.representation_natural κ (L.residualReducedKernelObject D m hm) T f p z

/-- Same geometric 2-power order gives nilpotence in this scalar-compatible representation. -/
theorem reducedKernelCoordinateRepresentation_unipotent
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r ∧
      (L.reducedKernelCoordinateRepresentation D m hm K x-1)^(2^r) = 0 ∧
      IsNilpotent (L.reducedKernelCoordinateRepresentation D m hm K x-1) := by
  let ρ : (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) →*
      Module.End K (K ⊗[κ] L.reducedKernelCoordinateSpace D m hm) :=
    L.reducedKernelCoordinateRepresentation D m hm K
  exact L.reducedKernelPoint_representation_unipotent D m hm K
    (Module.End K (K ⊗[κ] L.reducedKernelCoordinateSpace D m hm)) ρ x
end LocalDensityMass.BasedLattice
