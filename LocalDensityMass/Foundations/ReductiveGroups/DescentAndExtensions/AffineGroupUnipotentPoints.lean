import LocalDensityMass.Foundations.Representations.CharacteristicTwoUnipotence
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPointsInitial
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiCoordinateGroup
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic

/-! Read the affine group as its coordinate Hopf group and transfer
a uniform power equation to the unipotent-point predicate used by Milne 17.64. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineGroupUnipotentPoints

universe u

section Point

variable {k H : Type u} [Field k] [CharP k 2] [CommRing H] [HopfAlgebra k H]

/-- A power-of-two identity for a convolution point makes every one of its
finite comodule endomorphisms unipotent, with the same exponent. -/
theorem isUnipotentPoint_of_twoPower (g : WithConv (H →ₐ[k] k)) (n : ℕ)
    (h : g ^ (2 ^ n) = 1) : TauCeti.HopfAlgebra.IsUnipotentPoint g := by
  apply (TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mpr
  intro M
  let ρ : WithConv (H →ₐ[k] k) →* Module.End k (k ⊗[k] (M : Type u)) :=
    TauCeti.Comodule.pointsRepresentation M
  have hp : (ρ g) ^ (2 ^ n) = 1 := by
    calc
      (ρ g) ^ (2 ^ n) = ρ (g ^ (2 ^ n)) := (map_pow ρ g _).symm
      _ = 1 := by rw [h, map_one]
  simpa only [ρ, TauCeti.Comodule.pointsRepresentation_apply] using
    CharacteristicTwoUnipotence.sub_one_nilpotent (k := k) (ρ g) n hp

end Point

section Coordinate

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

variable {k : Type u} [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]

local notation "H" => NaiveOrthogonal.globalRing E

local instance coordinateHopf : HopfAlgebra k H := TauCetiGamma.hopfAlgebra E
local instance coordinateAlgebra : Algebra k H :=
  (TauCetiGamma.hopfAlgebra E).toBialgebra.toAlgebra
local instance coordinateCoalgebra : Coalgebra k H :=
  (TauCetiGamma.hopfAlgebra E).toBialgebra.toCoalgebra

/-- The canonical coordinate Spec isomorphism, with the group on the target. -/
def specIso : affine (A := k) H ≅ E :=
  (Grp.forget _).mapIso (TauCetiCoordinateGroup.coordinateIso E)

theorem specIso_hom_left : (specIso E).hom.left = E.left.isoSpec.inv :=
  TauCetiCoordinateGroup.coordinateIso_hom_left E

theorem specIso_hom_isMonHom : IsMonHom (specIso E).hom :=
  (TauCetiCoordinateGroup.coordinateIso E).hom.hom.isMonHom_hom

/-- The coordinate algebra has finite type for the scalar parent of the Hopf algebra. -/
theorem coordinateFinite [LocallyOfFiniteType E.hom] : Algebra.FiniteType k H := by
  change @Algebra.FiniteType k H _ _
    (TauCetiGamma.hopfAlgebra E).toBialgebra.toAlgebra
  rw [TauCetiGamma.algebra_eq E]
  exact ComponentAffine.globalFiniteType E

/-- Transport connectedness along the coordinate isomorphism. -/
theorem spec_connected [ConnectedSpace E.left] : ConnectedSpace (affine (A := k) H).left :=
  (Scheme.homeoOfIso ((Over.forget _).mapIso (specIso E))).connectedSpace_iff.mpr
    (show ConnectedSpace E.left from inferInstance)

variable {S : Over (NaiveOrthogonal.Base (A := k))} [GrpObj S]
  (j : E ⟶ S) [IsMonHom j]

/-- Precomposition with the coordinate isomorphism preserves the acting map. -/
theorem spec_comp_isMonHom : IsMonHom ((specIso E).hom ≫ j) := by
  letI := specIso_hom_isMonHom E
  infer_instance

omit [IsMonHom j] in
theorem spec_comp_closed [IsClosedImmersion j.left] :
    IsClosedImmersion ((specIso E).hom ≫ j).left := by
  change IsClosedImmersion ((specIso E).hom.left ≫ j.left)
  infer_instance

/-- The scheme point power equation is exactly the needed equation on convolution points. -/
theorem point_twoPower (n : ℕ)
    (h : ∀ p : affine (A := k) k ⟶ E, p ^ (2 ^ n) = 1)
    (g : WithConv (H →ₐ[k] k)) : g ^ (2 ^ n) = 1 := by
  let e := InitialTauCetiGammaPoints.pointsMulEquiv E k
  apply e.injective
  simpa only [map_pow, map_one] using h (e g)

variable [CharP k 2]

/-- The coordinate Hopf algebra supplies the point predicate for the affine orbit theorem. -/
theorem isUnipotentPoint (n : ℕ)
    (h : ∀ p : affine (A := k) k ⟶ E, p ^ (2 ^ n) = 1)
    (g : WithConv (H →ₐ[k] k)) : TauCeti.HopfAlgebra.IsUnipotentPoint g :=
  isUnipotentPoint_of_twoPower g n (point_twoPower E n h g)

end Coordinate

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineGroupUnipotentPoints
