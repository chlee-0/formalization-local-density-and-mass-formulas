import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacters
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance frobeniusSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance frobeniusSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

local instance frobeniusCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance frobeniusSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance frobeniusSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance frobeniusOwnReducedScheme : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance frobeniusOwnReducedGamma : _root_.IsReduced
    (centralElementaryGamma G) := inferInstance
local instance frobeniusOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (centralElementaryGamma G)) := by
  letI := centralElementary_connected G
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

/-- Primitive submodule of the same constructed Gamma(E). -/
abbrev centralPrimitives := PrimitiveFrobeniusCoordinates.Carrier κ
  (centralElementaryGamma G)

def centralPrimitiveFrobenius : centralPrimitives G →+
    centralPrimitives G := PrimitiveFrobeniusCoordinates.frobenius κ _

theorem centralPrimitiveFrobenius_value
    (r : centralPrimitives G) :
    (centralPrimitiveFrobenius G r : centralElementaryGamma G) =
      (r : centralElementaryGamma G)^2 := rfl

theorem centralPrimitiveFrobenius_smul
    (c : κ) (r : centralPrimitives G) :
    centralPrimitiveFrobenius G (c • r) =
      c^2 • centralPrimitiveFrobenius G r :=
  PrimitiveFrobeniusCoordinates.frobenius_smul κ _ c r

theorem centralPrimitiveFrobenius_iterate
    (j : ℕ) (r : centralPrimitives G) :
    ((centralPrimitiveFrobenius G)^[j] r :
      centralElementaryGamma G) =
      (r : centralElementaryGamma G)^(2^j) :=
  PrimitiveFrobeniusCoordinates.iterate_value κ _ j r

theorem centralPrimitiveFrobenius_iterate_smul
    (j : ℕ) (c : κ) (r : centralPrimitives G) :
    (centralPrimitiveFrobenius G)^[j] (c • r) =
      c^(2^j) • (centralPrimitiveFrobenius G)^[j] r :=
  PrimitiveFrobeniusCoordinates.iterate_smul κ _ j c r

/-- Every nonzero augmented coefficient has injective polynomial evaluation. -/
theorem centralGamma_aeval_injective
    (r : centralElementaryGamma G)
    (hε : AffineEtaleReduction.counit (A := κ) (centralElementaryGamma G) r = 0)
    (hr : r ≠ 0) : Function.Injective (Polynomial.aeval r :
      Polynomial κ →ₐ[κ] centralElementaryGamma G) :=
  AugmentedConnectedTranscendence.aeval_injective
    (AffineEtaleReduction.counit (A := κ) _) r hε hr

theorem centralPrimitive_aeval_injective
    (r : centralPrimitives G) (hr : r ≠ 0) :
    Function.Injective (Polynomial.aeval (r : centralElementaryGamma G) :
      Polynomial κ →ₐ[κ] centralElementaryGamma G) :=
  PrimitiveFrobeniusCoordinates.primitive_aeval_injective κ _ r hr

def centralPrimitiveFiniteAction (a : ℕ →₀ κ)
    (r : centralPrimitives G) : centralPrimitives G :=
  PrimitiveFrobeniusCoordinates.finiteAction κ _ a r

/-- Whole finite Frobenius-polynomial no-annihilator law, no supplied torsion certificate. -/
theorem centralPrimitiveFiniteAction_eq_zero_iff
    (a : ℕ →₀ κ) (r : centralPrimitives G) :
    centralPrimitiveFiniteAction G a r = 0 ↔ a = 0 ∨ r = 0 :=
  PrimitiveFrobeniusCoordinates.finiteAction_eq_zero_iff κ _ a r

/-- The constructed E character on every scheme test evaluates its Frobenius iterate. -/
theorem centralPrimitiveFrobenius_character_value
    (j : ℕ) (r : centralPrimitives G)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ centralElementaryObject G) :
    (AdditiveGroupScheme.schemePointsMulEquiv κ X (p ≫ centralPrimitiveMap G
      ((centralPrimitiveFrobenius G)^[j] r :
        centralElementaryGamma G))).toAdd =
      ((AdditiveGroupScheme.schemePointsMulEquiv κ X
        (p ≫ centralPrimitiveMap G r.1)).toAdd)^(2^j) := by
  rw [centralPrimitiveMap_value,centralPrimitiveMap_value,
    centralPrimitiveFrobenius_iterate,map_pow]

end LocalDensityMass.AffineCenter
