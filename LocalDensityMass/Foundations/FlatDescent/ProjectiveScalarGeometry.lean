import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedImage
import LocalDensityMass.Geometry.Residual.SymplecticNormalFixedSpace

/-! Geometry of the EXISTING inverse-matrix GL1 and scalar-product
source. A coordinate comparison derives smoothness. No scalar object is replaced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local notation "R" => NaiveOrthogonal.Ring (0 : Matrix (Fin 1) (Fin 1) k)
local notation "S" => standardPolynomialLocalization (k := k) (0 : Fin 1)

/-- The universal forward/inverse entries form a unit in the OLD GL1 ring. -/
def scalarCoordinateUnit : Rˣ :=
  scalarArrayEquiv R (NaiveOrthogonal.represented 0 (AlgHom.id k R))

/-- The existing polynomial-localization coordinate is an unit. -/
def scalarLocalizedUnit : Sˣ :=
  (IsLocalization.Away.algebraMap_isUnit ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k))).unit

theorem scalarLocalizedUnit_value :
    (scalarLocalizedUnit (k := k)).val =
      algebraMap (MvPolynomial (Fin 1) k) S (MvPolynomial.X 0) :=
  (show IsUnit (algebraMap (MvPolynomial (Fin 1) k) S (MvPolynomial.X 0)) from
    IsLocalization.Away.algebraMap_isUnit _).unit_spec

/-- Whole old inverse-matrix evaluation at the localized unit. -/
def scalarCoordinatesToLocalization : R →ₐ[k] S :=
  NaiveOrthogonal.lift 0 ((scalarArrayEquiv S).symm scalarLocalizedUnit)

/-- The inverse whole localization map evaluates X at the old universal unit. -/
def scalarCoordinatesFromLocalization : S →ₐ[k] R :=
  standardChartLift (fun _ : Fin 1 => (scalarCoordinateUnit (k := k)).val) 0
    (scalarCoordinateUnit (k := k)).isUnit

theorem scalarCoordinatesFromLocalization_coordinate :
    scalarCoordinatesFromLocalization (k := k)
      (algebraMap (MvPolynomial (Fin 1) k) S (MvPolynomial.X 0)) =
      (scalarCoordinateUnit (k := k)).val := by
  rw [scalarCoordinatesFromLocalization,standardChartLift_polynomial,MvPolynomial.aeval_X]

theorem scalarCoordinatesToLocalization_unit :
    scalarCoordinatesToLocalization (k := k) (scalarCoordinateUnit (k := k)).val =
      (scalarLocalizedUnit (k := k)).val := by
  change NaiveOrthogonal.lift 0 _ (Ideal.Quotient.mk _ (MvPolynomial.X (false,0,0))) = _
  rw [NaiveOrthogonal.lift_forward]
  rfl

/-- The entire old GL1 coordinate ring is recovered, including inverse entries. -/
theorem scalarCoordinates_left_inverse :
    (scalarCoordinatesFromLocalization (k := k)).comp scalarCoordinatesToLocalization = AlgHom.id k R := by
  apply (NaiveOrthogonal.represented 0).injective
  rw [NaiveOrthogonal.represented_natural,scalarCoordinatesToLocalization,NaiveOrthogonal.represented_lift]
  apply (scalarArrayEquiv R).injective
  apply Units.ext
  change scalarCoordinatesFromLocalization (k := k) (scalarLocalizedUnit (k := k)).val =
    (scalarCoordinateUnit (k := k)).val
  rw [scalarLocalizedUnit_value,scalarCoordinatesFromLocalization_coordinate]

/-- The entire localization is recovered, not just its generator value. -/
theorem scalarCoordinates_right_inverse :
    (scalarCoordinatesToLocalization (k := k)).comp scalarCoordinatesFromLocalization = AlgHom.id k S := by
  apply IsLocalization.algHom_ext (Submonoid.powers ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)))
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  change scalarCoordinatesToLocalization (k := k)
    (scalarCoordinatesFromLocalization (k := k) (algebraMap _ S (MvPolynomial.X 0))) = _
  rw [scalarCoordinatesFromLocalization_coordinate,scalarCoordinatesToLocalization_unit,scalarLocalizedUnit_value]
  rfl

/-- A coordinate equivalence for the same old GL1, with both whole inverse laws. -/
def scalarCoordinateEquiv : R ≃ₐ[k] S :=
  AlgEquiv.ofAlgHom scalarCoordinatesToLocalization scalarCoordinatesFromLocalization
    scalarCoordinates_right_inverse scalarCoordinates_left_inverse

/-- The forward entry is the same localized polynomial coordinate. -/
theorem scalarCoordinateEquiv_forward :
    scalarCoordinateEquiv (k := k) (Ideal.Quotient.mk _ (MvPolynomial.X (false,0,0))) =
      algebraMap (MvPolynomial (Fin 1) k) S (MvPolynomial.X 0) := by
  rw [scalarCoordinateEquiv,AlgEquiv.ofAlgHom_apply,scalarCoordinatesToLocalization,NaiveOrthogonal.lift_forward]
  exact scalarLocalizedUnit_value

/-- The old inverse entry is retained as the inverse universal unit. -/
theorem scalarCoordinateEquiv_inverse :
    scalarCoordinateEquiv (k := k) (Ideal.Quotient.mk _ (MvPolynomial.X (true,0,0))) =
      ((scalarLocalizedUnit (k := k))⁻¹).val := by
  rw [scalarCoordinateEquiv,AlgEquiv.ofAlgHom_apply,scalarCoordinatesToLocalization,NaiveOrthogonal.lift_inverse]
  rfl

/-- Smoothness belongs to the old GL1 coordinate algebra. -/
theorem scalarCoordinateRing_smooth : Algebra.Smooth k R := by
  letI : Algebra.Smooth k (MvPolynomial (Fin 1) k) := inferInstance
  letI : Algebra.Smooth (MvPolynomial (Fin 1) k) S :=
    Algebra.Smooth.of_isLocalization_Away (MvPolynomial.X (0 : Fin 1))
  letI : Algebra.Smooth k S := Algebra.Smooth.comp k (MvPolynomial (Fin 1) k) S
  exact Algebra.Smooth.of_equiv scalarCoordinateEquiv.symm

/-- Smoothness of the unchanged scheme and Spec k structural map. -/
theorem scalarObject_smooth : Smooth (Unitriangular.glObject k 1).hom := by
  letI := scalarCoordinateRing_smooth (k := k)
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem scalarObject_reduced : IsReduced (Unitriangular.glObject k 1).left := by
  letI := scalarObject_smooth (k := k)
  letI : IsAffine (Unitriangular.glObject k 1).left := by
    change IsAffine (Spec (.of R))
    infer_instance
  exact AffineReducedField.smooth_reduced _

/-- The product is smooth by its pullback projection and composition. -/
theorem saturatedSource_smooth (E : Over (NaiveOrthogonal.Base (A := k)))
    [Smooth E.hom] : Smooth (Unitriangular.glObject k 1 ⊗ E).hom := by
  letI := scalarObject_smooth (k := k)
  change Smooth (pullback.fst _ _ ≫ (Unitriangular.glObject k 1).hom)
  infer_instance

/-- Reducedness of the scalar-product source, with no perfectness shortcut. -/
theorem saturatedSource_reduced (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [Smooth E.hom] : IsReduced (Unitriangular.glObject k 1 ⊗ E).left := by
  letI := saturatedSource_smooth E
  letI := (saturatedSource_geometry E).1
  exact AffineReducedField.smooth_reduced _
end LocalDensityMass.RepresentationProjectiveCharts
