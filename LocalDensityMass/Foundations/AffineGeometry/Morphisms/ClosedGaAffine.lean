import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedGaTorsor
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedGaDimension
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineGaExtensionPolynomial
import LocalDensityMass.Foundations.Unipotence.GaExtensionSection
import LocalDensityMass.Foundations.Unipotence.GaExtensionSectionComparison

/-! Affine trivialization of the given closed normal Ga quotient.
The scalar map is the invariant inclusion. Its derived faithful
flatness and entire unit pullback construct the polynomial coordinate,
scheme section and product isomorphism. No section or group splitting is input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ClosedGa
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
local instance affineContinuationGaGroup : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance affineContinuationGaAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [Smooth G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)), (GroupSchemeKernel.pointHom jGa X).range.Normal)
local instance affineContinuationFinite : LocallyOfFiniteType G.hom := inferInstance
local instance affineContinuationQGroup : GrpObj (quotientObject jGa hN) := quotientGroup jGa hN
local instance affineContinuationProjectionHom : IsMonHom (projection jGa hN) := projection_isMonHom jGa hN
local instance affineContinuationQAffine : IsAffine (quotientObject jGa hN).left := inferInstanceAs (IsAffine (Spec _))

/-- The entire literal invariant algebra; normality remains visible in the
coordinate type so canonical GROUP instance arguments can be inferred. -/
def cokernelAffineAlgebra
    (_hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)),
      (GroupSchemeKernel.pointHom jGa X).range.Normal) :
    Subalgebra κ (NaiveOrthogonal.globalRing G) := RightInvariantAffine.invariants jGa

local instance affineGGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance affineGAffine : IsAffine (G).left :=
  inferInstance
local instance affineGaGroup : GrpObj (AdditiveGroupScheme.object κ) :=
  AdditiveGroupScheme.groupObject κ
local instance affineQGroup : GrpObj ((quotientObject jGa hN)) :=
  (quotientGroup jGa hN)
local instance affineQCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    ((cokernelAffineAlgebra (jGa := jGa) hN))) :=
  (quotientGroup jGa hN)
local instance affineGCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup (G)
local instance affineGammaHom : IsMonHom
    (ComponentAffine.globalIso (G)).hom :=
  CategoryTheory.isMonHom_ofIso _
local instance affineGammaInvHom : IsMonHom
    (ComponentAffine.globalIso (G)).inv :=
  CategoryTheory.instIsMonHomInvOfHom _
local instance affineProjectionHom : IsMonHom ((projection jGa hN)) :=
  (projection_isMonHom jGa hN)
local instance affineInclusionHom : IsMonHom (jGa) :=
  (inferInstance : IsMonHom jGa)

local instance invariantScalarAlgebra : Algebra ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G)) :=
  ((cokernelAffineAlgebra (jGa := jGa) hN)).val.toRingHom.toAlgebra
local instance invariantScalarTower : IsScalarTower κ ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G)) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (((cokernelAffineAlgebra (jGa := jGa) hN)).val.commutes a).symm)

include hN

/-- The descended scalar map is exactly the whole invariant inclusion. -/
theorem cokernelAffine_scalarMap :
    IsScalarTower.toAlgHom κ ((cokernelAffineAlgebra (jGa := jGa) hN))
      (NaiveOrthogonal.globalRing (G)) =
    ((cokernelAffineAlgebra (jGa := jGa) hN)).val := by
  ext b
  rfl

/-- Entire projection square with the Gamma-Spec iso. -/
theorem cokernelAffine_projection_expression :
    (projection jGa hN) =
      (ComponentAffine.globalIso (G)).hom ≫
        AffineGaExtensionDescent.projection (k := κ) ((cokernelAffineAlgebra (jGa := jGa) hN))
          (NaiveOrthogonal.globalRing (G)) := by
  rw [AffineGaExtensionDescent.projection,cokernelAffine_scalarMap (jGa := jGa) (hN := hN)]
  exact (AffineAugmentationKernel.expression ((projection jGa hN))).trans
    (congrArg (fun z => (ComponentAffine.globalIso (G)).hom ≫
      AffineEtaleReduction.affineMap z) ((RightInvariantAffine.projection_coordinates jGa)))

/-- Inverse Gamma-Spec triangle retains the same quotient projection. -/
theorem cokernelAffine_projection_triangle :
    (ComponentAffine.globalIso (G)).inv ≫
      (projection jGa hN) =
    AffineGaExtensionDescent.projection (k := κ) ((cokernelAffineAlgebra (jGa := jGa) hN))
      (NaiveOrthogonal.globalRing (G)) :=
  (congrArg (fun z => (ComponentAffine.globalIso (G)).inv ≫ z)
    (cokernelAffine_projection_expression (jGa := jGa) (hN := hN))).trans
    ((ComponentAffine.globalIso (G)).inv_hom_id_assoc _)

local instance nativeProjectionHom : IsMonHom
    (AffineGaExtensionDescent.projection (k := κ) ((cokernelAffineAlgebra (jGa := jGa) hN))
      (NaiveOrthogonal.globalRing (G))) := by
  letI : IsMonHom ((projection jGa hN)) :=
    (projection_isMonHom jGa hN)
  have hc : IsMonHom
      ((ComponentAffine.globalIso (G)).inv ≫
        (projection jGa hN)) :=
    CategoryTheory.instIsMonHomComp _ _
  exact (cokernelAffine_projection_triangle (jGa := jGa) (hN := hN)) ▸ hc

/-- Same chosen Ga in the affine coordinates. -/
def cokernelAffineInclusion : AdditiveGroupScheme.object κ ⟶
    AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (G)) :=
  jGa ≫
    (ComponentAffine.globalIso (G)).hom
local instance nativeInclusionHom : IsMonHom (cokernelAffineInclusion (jGa := jGa)) :=
  CategoryTheory.instIsMonHomComp _ _

/-- The whole proved unit square is transported, not supplied as a certificate. -/
theorem cokernelAffine_isPullback : IsPullback
    (cokernelAffineInclusion (jGa := jGa)) (toUnit _)
    (AffineGaExtensionDescent.projection (k := κ) ((cokernelAffineAlgebra (jGa := jGa) hN))
      (NaiveOrthogonal.globalRing (G)))
    η[(quotientObject jGa hN)] := by
  exact ((cokernel_isPullback (jGa := jGa) (hN := hN))).of_iso (Iso.refl _)
    (ComponentAffine.globalIso (G))
    (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom,Category.id_comp]; rfl)
    (by exact Subsingleton.elim _ _)
    (by
      exact (Category.comp_id ((projection jGa hN))).trans
        (cokernelAffine_projection_expression (jGa := jGa) (hN := hN)))
    (by
      exact (Category.comp_id η[(quotientObject jGa hN)]).trans
        (Category.id_comp η[(quotientObject jGa hN)]).symm)

/-- Whole polynomial coordinate over the same invariant algebra. -/
def cokernelPolynomialEquiv :
    MvPolynomial Unit ((cokernelAffineAlgebra (jGa := jGa) hN)) ≃ₐ[(cokernelAffineAlgebra (jGa := jGa) hN)]
      NaiveOrthogonal.globalRing (G) := by
  exact @AffineGaExtensionPolynomial.polynomialIso κ inferInstance
    ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G))
    inferInstance inferInstance inferInstance inferInstance
    (invariantScalarAlgebra (jGa := jGa) (hN := hN)) (invariantScalarTower (jGa := jGa) (hN := hN))
    (affineQCoordinateGroup (jGa := jGa) (hN := hN)) (affineGCoordinateGroup (G := G))
    (nativeProjectionHom (jGa := jGa) (hN := hN)) (cokernelAffineInclusion (jGa := jGa))
    (nativeInclusionHom (jGa := jGa)) (cokernelAffine_isPullback (jGa := jGa) (hN := hN))
    ((cokernel_finiteType_faithfullyFlat (jGa := jGa) (hN := hN))).2

/-- Coefficient triangle for the whole polynomial equivalence. -/
theorem cokernelPolynomialEquiv_coeff (b : (cokernelAffineAlgebra (jGa := jGa) hN)) :
    cokernelPolynomialEquiv (jGa := jGa) (hN := hN) (MvPolynomial.C b) =
      ((cokernelAffineAlgebra (jGa := jGa) hN)).val b :=
  (cokernelPolynomialEquiv (jGa := jGa) (hN := hN)).commutes b

/-- The zero-coordinate scheme section transported back to given G. -/
def cokernelRawSection : (quotientObject jGa hN) ⟶
    G := by
  exact @AffineGaExtensionSection.rawSection κ inferInstance
    ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G))
    inferInstance inferInstance inferInstance inferInstance
    (invariantScalarAlgebra (jGa := jGa) (hN := hN)) (invariantScalarTower (jGa := jGa) (hN := hN))
    (affineQCoordinateGroup (jGa := jGa) (hN := hN)) (affineGCoordinateGroup (G := G))
    (nativeProjectionHom (jGa := jGa) (hN := hN)) (cokernelAffineInclusion (jGa := jGa))
    (nativeInclusionHom (jGa := jGa)) (cokernelAffine_isPullback (jGa := jGa) (hN := hN))
    ((cokernel_finiteType_faithfullyFlat (jGa := jGa) (hN := hN))).2 ≫
    (ComponentAffine.globalIso (G)).inv

theorem cokernelRawSection_projection :
    cokernelRawSection (jGa := jGa) (hN := hN) ≫ (projection jGa hN) = 𝟙 _ := by
  change ((@AffineGaExtensionSection.rawSection κ inferInstance
    ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G))
    inferInstance inferInstance inferInstance inferInstance
    (invariantScalarAlgebra (jGa := jGa) (hN := hN)) (invariantScalarTower (jGa := jGa) (hN := hN))
    (affineQCoordinateGroup (jGa := jGa) (hN := hN)) (affineGCoordinateGroup (G := G))
    (nativeProjectionHom (jGa := jGa) (hN := hN)) (cokernelAffineInclusion (jGa := jGa))
    (nativeInclusionHom (jGa := jGa)) (cokernelAffine_isPullback (jGa := jGa) (hN := hN))
    ((cokernel_finiteType_faithfullyFlat (jGa := jGa) (hN := hN))).2) ≫
    (ComponentAffine.globalIso (G)).inv) ≫
      (projection jGa hN) = 𝟙 _
  rw [Category.assoc,cokernelAffine_projection_triangle (jGa := jGa) (hN := hN)]
  exact @AffineGaExtensionSection.rawSection_projection κ inferInstance
    ((cokernelAffineAlgebra (jGa := jGa) hN))
    (NaiveOrthogonal.globalRing (G))
    inferInstance inferInstance inferInstance inferInstance
    (invariantScalarAlgebra (jGa := jGa) (hN := hN)) (invariantScalarTower (jGa := jGa) (hN := hN))
    (affineQCoordinateGroup (jGa := jGa) (hN := hN)) (affineGCoordinateGroup (G := G))
    (nativeProjectionHom (jGa := jGa) (hN := hN)) (cokernelAffineInclusion (jGa := jGa))
    (nativeInclusionHom (jGa := jGa)) (cokernelAffine_isPullback (jGa := jGa) (hN := hN))
    ((cokernel_finiteType_faithfullyFlat (jGa := jGa) (hN := hN))).2

/-- Constructed section normalized at the unit. -/
def cokernelSection : (quotientObject jGa hN) ⟶
    G :=
  GroupSchemeSection.normalize (cokernelRawSection (jGa := jGa) (hN := hN))

theorem cokernelSection_projection :
    cokernelSection (jGa := jGa) (hN := hN) ≫ (projection jGa hN) = 𝟙 _ :=
  GroupSchemeSection.normalize_projection _ _ (cokernelRawSection_projection (jGa := jGa) (hN := hN))

theorem cokernelSection_unit :
    η[(quotientObject jGa hN)] ≫ cokernelSection (jGa := jGa) (hN := hN) =
      η[G] :=
  GroupSchemeSection.normalize_unit _

/-- Literal base-field underlying SCHEME product;no GROUP section is asserted. -/
def cokernelProductIso : G ≅
    (quotientObject jGa hN) ⊗ AdditiveGroupScheme.object κ :=
  GaExtensionSectionComparison.schemeIso ((projection jGa hN))
    (jGa) ((cokernel_isPullback (jGa := jGa) (hN := hN)))
    (cokernelSection (jGa := jGa) (hN := hN)) (cokernelSection_projection (jGa := jGa) (hN := hN))

/-- Both quotient projection triangles of the constructed product. -/
theorem cokernelProductIso_projections :
    (cokernelProductIso (jGa := jGa) (hN := hN)).hom ≫ fst _ _ =
      (projection jGa hN) ∧
    (cokernelProductIso (jGa := jGa) (hN := hN)).inv ≫ (projection jGa hN) =
      fst _ _ :=
  ⟨lift_fst _ _,GaExtensionSectionComparison.fromProduct_projection _ _
    ((cokernel_isPullback (jGa := jGa) (hN := hN))) _ (cokernelSection_projection (jGa := jGa) (hN := hN))⟩

/-- The inverse is the section followed by given Ga action. -/
theorem cokernelProductIso_inverse_formula :
    (cokernelProductIso (jGa := jGa) (hN := hN)).inv =
      (fst _ _ ≫ cokernelSection (jGa := jGa) (hN := hN)) *
        (snd _ _ ≫ jGa) := rfl

end LocalDensityMass.ClosedGa
