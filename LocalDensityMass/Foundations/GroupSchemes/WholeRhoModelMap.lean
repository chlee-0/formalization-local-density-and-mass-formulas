import LocalDensityMass.Foundations.FlatDescent.WholeRhoTensor
import LocalDensityMass.Geometry.Smoothening.SmootheningGroup

/-! The whole fibre maps to the same smoothening, over its naive comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]

/-- Both inverse arrays of the whole-fibre point give its naive isometry. -/
def wholeRhoNaivePoint (f : L.wholeRhoFibreRing D →ₐ[A] R) :
    NaiveOrthogonal.Point L.gram R := by
  let U := L.stableTensorUnitMatrix D R (L.wholeRhoFibrePointEquiv D R f).val
  exact
    { matrix := U.val
      inverse := U.inv
      mul_inverse := U.val_inv
      inverse_mul := U.inv_val
      gram_eq := L.wholeRhoFibrePoint_matrix D R f }

/-- The forward matrix is the same formal-unit matrix on every receiver. -/
theorem wholeRhoNaivePoint_matrix (f : L.wholeRhoFibreRing D →ₐ[A] R) :
    (L.wholeRhoNaivePoint D R f).matrix =
      L.unitMonoidMatrix D R (L.wholeRhoFibrePointEquiv D R f).val.val := rfl

/-- The inverse matrix is the same formal inverse, without receiving flatness. -/
theorem wholeRhoNaivePoint_inverse (f : L.wholeRhoFibreRing D →ₐ[A] R) :
    (L.wholeRhoNaivePoint D R f).inverse =
      L.unitMonoidMatrix D R ((L.wholeRhoFibrePointEquiv D R f).val⁻¹).val := rfl

/-- The universal whole-fibre unit defines the entire naive coordinate map. -/
def wholeRhoNaiveCoordinateMap :
    NaiveOrthogonal.Ring L.gram →ₐ[A] L.wholeRhoFibreRing D :=
  NaiveOrthogonal.lift L.gram
    (L.wholeRhoNaivePoint D (L.wholeRhoFibreRing D) (AlgHom.id A _))

/-- Every forward coordinate is retained by the universal naive comparison. -/
theorem wholeRhoNaiveCoordinateMap_forward (i j : Fin n) :
    L.wholeRhoNaiveCoordinateMap D
      (Ideal.Quotient.mk _ (MvPolynomial.X (false,i,j))) =
        L.unitMonoidMatrix D (L.wholeRhoFibreRing D)
          (L.wholeRhoFibrePointEquiv D (L.wholeRhoFibreRing D)
            (AlgHom.id A _)).val.val i j :=
  NaiveOrthogonal.lift_forward L.gram _ i j

/-- Every inverse coordinate uses the same universal formal inverse. -/
theorem wholeRhoNaiveCoordinateMap_inverse (i j : Fin n) :
    L.wholeRhoNaiveCoordinateMap D
      (Ideal.Quotient.mk _ (MvPolynomial.X (true,i,j))) =
        L.unitMonoidMatrix D (L.wholeRhoFibreRing D)
          ((L.wholeRhoFibrePointEquiv D (L.wholeRhoFibreRing D)
            (AlgHom.id A _)).val⁻¹).val i j :=
  NaiveOrthogonal.lift_inverse L.gram _ i j

variable [IsAdicComplete (maximalIdeal A) A]

/-- The same smooth-equivalence applies to the internally smooth whole fibre. -/
def wholeRhoToSourceCoordinateMap (m : ℕ) :
    (L.geometricDilatationStage D m).carrier →ₐ[A] L.wholeRhoFibreRing D := by
  letI := L.wholeRhoFibre_smooth D
  exact (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m
    (L.wholeRhoFibreRing D)).symm
      (L.wholeRhoNaivePoint D (L.wholeRhoFibreRing D) (AlgHom.id A _))

/-- The point is the universal whole-fibre isometry. -/
theorem wholeRhoToSourceCoordinateMap_point (m : ℕ) :
    letI := L.wholeRhoFibre_smooth D
    L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m
      (L.wholeRhoFibreRing D) (L.wholeRhoToSourceCoordinateMap D m) =
        L.wholeRhoNaivePoint D (L.wholeRhoFibreRing D) (AlgHom.id A _) := by
  letI := L.wholeRhoFibre_smooth D
  exact (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m
    (L.wholeRhoFibreRing D)).apply_symm_apply _

/-- The entire naive algebra triangle commutes, not only matrix field points. -/
theorem wholeRhoToSourceCoordinateMap_comparison (m : ℕ) :
    (L.wholeRhoToSourceCoordinateMap D m).comp
      (L.geometricDilatationSourceCoordinateMap D m) = L.wholeRhoNaiveCoordinateMap D := by
  letI := L.wholeRhoFibre_smooth D
  apply (NaiveOrthogonal.represented L.gram).injective
  rw [←L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m,
    L.wholeRhoToSourceCoordinateMap_point D m]
  exact (NaiveOrthogonal.represented_lift L.gram _).symm

/-- The scheme arrow has the same A-structure on both models. -/
def wholeRhoToSourceOverMap (m : ℕ) :
    affine (A := A) (L.wholeRhoFibreRing D) ⟶
      affine (A := A) (L.geometricDilatationStage D m).carrier :=
  affineMap (L.wholeRhoToSourceCoordinateMap D m)

/-- The scheme arrow lies over the same whole naive comparison morphism. -/
theorem wholeRhoToSourceOverMap_comparison (m : ℕ) :
    L.wholeRhoToSourceOverMap D m ≫ L.geometricDilatationSourceComparisonOver D m =
      affineMap (L.wholeRhoNaiveCoordinateMap D) := by
  change affineMap (L.wholeRhoToSourceCoordinateMap D m) ≫
    affineMap (L.geometricDilatationSourceCoordinateMap D m) = _
  rw [←affineMap_comp,L.wholeRhoToSourceCoordinateMap_comparison D m]
end LocalDensityMass.BasedLattice
