import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityFiniteRepresentation
import LocalDensityMass.Foundations.Representations.TensorPowerSchemeRepresentation

/-! Finite coordinate tensor powers of same Gtilde0 stabilizer
representation, with primitive alternating vectors and all-scheme
translated determinant coordinates. No line stabilizer or Kpi equality is
assumed or claimed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelIdentityTensorGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelIdentityTensorCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) :=
  L.repCarrierFinite D m hm
abbrev u0TensorIndex (d : ℕ) :=
  FiniteTensorMatrix.Index (Module.finrank κ (L.u0FiniteCoordinateCarrier D m hm)) d

/-- Finite coordinate tensor basis of the same carrier. -/
def u0TensorCoordinateBasis (d : ℕ) :
    Basis (Fin (Fintype.card (L.u0TensorIndex D m hm d))) κ (L.u0TensorIndex D m hm d → κ) :=
  TensorPowerScheme.basis (k := κ) _ d

/-- Group scheme representation in every tensor degree,
including the degree-zero line and empty carrier. -/
def u0TensorSchemeRepresentation (d : ℕ) : SchemeLinear.Representation
    (L.identityKernelObject D m) (L.u0TensorCoordinateBasis D m hm d) :=
  TensorPowerScheme.representation _ d (L.u0FiniteCoordinateBasis D m hm)
    (L.u0FiniteSchemeRepresentation D m hm)

/-- The required degree is the dimension of same ideal space. -/
abbrev u0IdealTensorDegree := Module.finrank κ (L.u0FiniteIdealSpace D m hm)

/-- Ambient tensor representation at exactly dim(W), without a supplied
exterior representation, adapted basis, line or stabilizer certificate. -/
def u0IdealTensorSchemeRepresentation : SchemeLinear.Representation
    (L.identityKernelObject D m)
      (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm)) :=
  L.u0TensorSchemeRepresentation D m hm (L.u0IdealTensorDegree D m hm)

/-- Typed whole inverse-array point of the same-V representation. -/
def u0FinitePointArrays
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Module.finrank κ (L.u0FiniteCoordinateCarrier D m hm)))
      (Fin (Module.finrank κ (L.u0FiniteCoordinateCarrier D m hm))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (L.u0FiniteSchemeRepresentation D m hm).morphism)

/-- Typed whole inverse-array point of the constructed tensor representation. -/
def u0TensorPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (L.u0TensorIndex D m hm d)))
      (Fin (Fintype.card (L.u0TensorIndex D m hm d))) κ) (NaiveOrthogonal.globalRing X) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (L.u0TensorSchemeRepresentation D m hm d).morphism)

/-- Typed coefficient tensor power of the same whole point arrays. -/
def u0TensorPowerPointArrays (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    NaiveOrthogonal.Point (0 : Matrix
      (Fin (Fintype.card (L.u0TensorIndex D m hm d)))
      (Fin (Fintype.card (L.u0TensorIndex D m hm d))) κ) (NaiveOrthogonal.globalRing X) :=
  TensorPowerScheme.point _ d (NaiveOrthogonal.globalRing X) (L.u0FinitePointArrays D m hm X p)

/-- Both arrays retain all entry products on every scheme test. -/
theorem u0TensorSchemeRepresentation_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    L.u0TensorPointArrays D m hm d X p = L.u0TensorPowerPointArrays D m hm d X p :=
  TensorPowerScheme.representation_scheme_points _ d (L.u0FiniteCoordinateBasis D m hm) _ X p

/-- Translated primitive alternating generators have the entire determinant
minor coordinates of the same group point, on every scheme. -/
theorem u0TensorAlternatingCoordinates_allScheme (d : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m)
    (j i : L.u0TensorIndex D m hm d) :
    (L.u0TensorPointArrays D m hm d X p).matrix.mulVec
        (FiniteTensorMatrix.numberedAlternating j) (FiniteTensorMatrix.number _ d i) =
    ((L.u0FinitePointArrays D m hm X p).matrix.submatrix i j).det := by
  rw [u0TensorSchemeRepresentation_allScheme]
  exact FiniteTensorMatrix.numbered_mulVec_alternating _ j i

/-- The retained ordered coordinate of each injective alternating tuple is one
in every receiving algebra, including degree zero and characteristic two. -/
theorem u0TensorAlternatingPrimitive (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T]
    (j : L.u0TensorIndex D m hm d) (hj : Function.Injective j) :
    FiniteTensorMatrix.numberedAlternating (R := T) j (FiniteTensorMatrix.number _ d j) = 1 :=
  FiniteTensorMatrix.numberedAlternating_self j hj
/-- These are scalar extensions of the same residue field alternating vector,
not unrelated vectors chosen separately over receiving rings. -/
theorem u0TensorAlternatingScalar (d : ℕ)
    (T : Type u) [CommRing T] [Algebra κ T] (j : L.u0TensorIndex D m hm d)
    (i : Fin (Fintype.card (L.u0TensorIndex D m hm d))) :
    algebraMap κ T (FiniteTensorMatrix.numberedAlternating (R := κ) j i) =
      FiniteTensorMatrix.numberedAlternating (R := T) j i :=
  FiniteTensorMatrix.numberedAlternating_map (algebraMap κ T) j i
end LocalDensityMass.BasedLattice
