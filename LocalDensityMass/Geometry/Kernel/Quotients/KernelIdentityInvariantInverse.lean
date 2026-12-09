import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineInverse
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantQuotient
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityNormality

/-! Residue field inversion and unit coefficients on same invariant
affine candidate, constructed from U⁰'s proved ambient normality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance invariantInverseG0AffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance invariantInverseG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantInverseU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantInverseU0Hom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance invariantInverseHGroup : GrpObj (L.residualProductTarget D) :=
  L.residualProductGroup D
local instance invariantInverseHAffine : IsAffine (L.residualProductTarget D).left :=
  (L.residualProduct_geometry D).1
local instance invariantInverseResidualHom : IsMonHom (L.identityResidualMap D m hm) :=
  L.invariantQuotientResidualHom D m hm

/-- Same U⁰ ambient normality gives the whole left coset equation,
on every base-scheme test, with no test/Gamma hypotheses. -/
theorem identityRightInvariantProjection_left_coset
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (g : X ⟶ L.identityKernelObject D m)
    (u : X ⟶ L.reducedKernelIdentityObject D m hm) :
    ((u ≫ L.reducedKernelIdentityToIdentity D m hm) * g) ≫
        L.identityRightInvariantProjection D m hm =
      g ≫ L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.projection_left_coset _
    (L.reducedKernelIdentityToIdentity_normal D m hm) X g u

/-- Entire left-invariance of every coefficient of same B. -/
theorem identityRightInvariant_left_coordinates :
    (NaiveOrthogonal.globalPullback ((snd _ _ ≫ L.reducedKernelIdentityToIdentity D m hm) * fst _ _)).comp
        (L.identityRightInvariantRing D m hm).val =
      (NaiveOrthogonal.globalPullback (fst (L.identityKernelObject D m)
        (L.reducedKernelIdentityObject D m hm))).comp (L.identityRightInvariantRing D m hm).val :=
  RightInvariantAffine.left_invariant_coordinates _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- The whole inverse map is right-U⁰-invariant, before evaluation. -/
theorem identityRightInvariant_inverse_invariant :
    L.identityRightAction D m hm ≫
        (𝟙 (L.identityKernelObject D m))⁻¹ ≫ L.identityRightInvariantProjection D m hm =
      fst _ _ ≫ (𝟙 (L.identityKernelObject D m))⁻¹ ≫ L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.inverse_invariant _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Residue field inverse algebra map on same B. -/
def identityRightInvariantInverseAlgebra : L.identityRightInvariantRing D m hm →ₐ[κ]
    L.identityRightInvariantRing D m hm :=
  RightInvariantAffine.inverseAlgebra _ (L.reducedKernelIdentityToIdentity_normal D m hm)

theorem identityRightInvariantInverseAlgebra_coordinates :
    (L.identityRightInvariantRing D m hm).val.comp (L.identityRightInvariantInverseAlgebra D m hm) =
      (NaiveOrthogonal.globalPullback ((𝟙 (L.identityKernelObject D m))⁻¹)).comp
        (L.identityRightInvariantRing D m hm).val :=
  RightInvariantAffine.inverseAlgebra_coordinates _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Entire inversion of same Spec(B); no inverse or factor certificate. -/
def identityRightInvariantInverse : L.identityRightInvariantObject D m hm ⟶
    L.identityRightInvariantObject D m hm :=
  RightInvariantAffine.inverse _ (L.reducedKernelIdentityToIdentity_normal D m hm)

theorem identityRightInvariantInverse_triangle :
    L.identityRightInvariantProjection D m hm ≫ L.identityRightInvariantInverse D m hm =
      (𝟙 (L.identityKernelObject D m))⁻¹ ≫ L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.inverse_triangle _ (L.reducedKernelIdentityToIdentity_normal D m hm)

theorem identityRightInvariantInverse_square :
    L.identityRightInvariantInverse D m hm ≫ L.identityRightInvariantInverse D m hm =
      𝟙 (L.identityRightInvariantObject D m hm) :=
  RightInvariantAffine.inverse_square _ (L.reducedKernelIdentityToIdentity_normal D m hm)

theorem identityRightInvariantInverseAlgebra_square :
    (L.identityRightInvariantInverseAlgebra D m hm).comp
        (L.identityRightInvariantInverseAlgebra D m hm) =
      AlgHom.id κ (L.identityRightInvariantRing D m hm) :=
  RightInvariantAffine.inverseAlgebra_square _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- The unit section projected into same affine candidate. -/
def identityRightInvariantUnit : AffineEtaleReduction.affine (A := κ) κ ⟶
    L.identityRightInvariantObject D m hm :=
  RightInvariantAffine.unit (L.reducedKernelIdentityToIdentity D m hm)

/-- Residue field unit coefficients, not a supplied counit. -/
def identityRightInvariantUnitAlgebra : L.identityRightInvariantRing D m hm →ₐ[κ] κ :=
  RightInvariantAffine.unitAlgebra (L.reducedKernelIdentityToIdentity D m hm)

theorem identityRightInvariantUnitAlgebra_scheme :
    AffineEtaleReduction.affineMap (L.identityRightInvariantUnitAlgebra D m hm) =
      L.identityRightInvariantUnit D m hm := RightInvariantAffine.unitAlgebra_scheme _

theorem identityRightInvariantUnit_inverse :
    L.identityRightInvariantUnit D m hm ≫ L.identityRightInvariantInverse D m hm =
      L.identityRightInvariantUnit D m hm :=
  RightInvariantAffine.unit_inverse _ (L.reducedKernelIdentityToIdentity_normal D m hm)

theorem identityRightInvariantUnitAlgebra_inverse :
    (L.identityRightInvariantUnitAlgebra D m hm).comp (L.identityRightInvariantInverseAlgebra D m hm) =
      L.identityRightInvariantUnitAlgebra D m hm :=
  RightInvariantAffine.unitAlgebra_inverse _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- The same residual factor preserves the entire constructed inverse.
This requires no group structure on the invariant affine candidate. -/
theorem identityRightInvariantResidualFactor_inverse :
    L.identityRightInvariantInverse D m hm ≫ L.identityRightInvariantResidualFactor D m hm =
      (L.identityRightInvariantResidualFactor D m hm)⁻¹ := by
  apply RightInvariantAffine.scheme_precomposition_injective
    (L.reducedKernelIdentityToIdentity D m hm) (L.residualProductTarget D)
  change L.identityRightInvariantProjection D m hm ≫
      L.identityRightInvariantInverse D m hm ≫ L.identityRightInvariantResidualFactor D m hm =
    L.identityRightInvariantProjection D m hm ≫ (L.identityRightInvariantResidualFactor D m hm)⁻¹
  have hq : L.identityRightInvariantProjection D m hm ≫
      L.identityRightInvariantResidualFactor D m hm = L.identityResidualMap D m hm :=
    L.identityRightInvariantResidualFactor_triangle D m hm
  rw [← Category.assoc, L.identityRightInvariantInverse_triangle, Category.assoc,
    hq, GrpObj.inv_comp, Category.id_comp, GrpObj.comp_inv, hq]

/-- The same residual factor sends the unit section to the
true residual group identity on the entire base-scheme. -/
theorem identityRightInvariantResidualFactor_unit :
    L.identityRightInvariantUnit D m hm ≫ L.identityRightInvariantResidualFactor D m hm =
      (1 : AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductTarget D) := by
  have hq : L.identityRightInvariantProjection D m hm ≫
      L.identityRightInvariantResidualFactor D m hm = L.identityResidualMap D m hm :=
    L.identityRightInvariantResidualFactor_triangle D m hm
  change ((1 : AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m) ≫
    L.identityRightInvariantProjection D m hm) ≫ _ = _
  rw [Category.assoc, hq, MonObj.one_comp]

end LocalDensityMass.BasedLattice
