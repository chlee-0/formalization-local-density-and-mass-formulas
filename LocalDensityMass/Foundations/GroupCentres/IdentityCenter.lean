import LocalDensityMass.Foundations.GroupCentres.AffineCenter
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityCore
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter

/-! The splitting of the unipotent kernel group-centre equations on same residue field U⁰.
The whole quotient and closed inclusion are constructed. Group structure,
reduced connected positive-dimensional centre and central Ga remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance identityCenterGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance identityCenterAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance identityCenterCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _

/-- Ideal in the whole Gamma algebra of U⁰. -/
abbrev identityCenterIdeal := AffineGroupCenter.ideal (k := κ)
  (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))
/-- Residue field closed centre scheme, without reduction or a model. -/
abbrev identityCenterObject := AffineGroupCenter.object (k := κ)
  (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))
def identityCenterInclusion : L.identityCenterObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  AffineCenter.centerInclusion (L.reducedKernelIdentityObject D m hm)

theorem identityCenterInclusion_closed :
    IsClosedImmersion (L.identityCenterInclusion D m hm).left :=
  AffineCenter.centerInclusion_closed (L.reducedKernelIdentityObject D m hm)

/-- Centre inclusion commutes with every point over every
commutative algebra,including zero/nonreduced/nonflat algebras. -/
theorem identityCenterPoint_commute (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityCenterObject D m hm)
    (q : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (p ≫ L.identityCenterInclusion D m hm) q :=
  AffineCenter.centerPoint_commute (L.reducedKernelIdentityObject D m hm) T p q

end LocalDensityMass.BasedLattice
