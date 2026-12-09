import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineQuotient
import LocalDensityMass.Geometry.Components.KernelComparison.KernelIdentityComponent
import LocalDensityMass.Geometry.Residual.ResidualProductGeometry

/-! The right-U⁰-invariant algebra of same Gtilde⁰, its
affine coequalizer, and the induced residual map. A group/fppf
quotient, finite type, faithful flatness and reductivity are not asserted. -/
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
local instance invariantQuotientAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance invariantQuotientAmbientAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance invariantQuotientGAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance invariantQuotientG0AffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance invariantQuotientG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantQuotientU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantQuotientGGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance invariantQuotientHGroup : GrpObj (L.residualProductTarget D) :=
  L.residualProductGroup D
local instance invariantQuotientG0Hom : IsMonHom (L.identityKernelInclusion D m) :=
  L.identityKernelInclusion_isMonHom D m
local instance invariantQuotientU0Hom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance invariantQuotientPhiHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm
local instance invariantQuotientHAffine : IsAffine (L.residualProductTarget D).left :=
  (L.residualProduct_geometry D).1

/-- The algebra of all right-U⁰-invariant global functions on same
Gtilde⁰. No invariant algebra or quotient model is received. -/
def identityRightInvariantRing : Subalgebra κ
    (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) :=
  RightInvariantAffine.invariants (L.reducedKernelIdentityToIdentity D m hm)

def identityRightInvariantObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  RightInvariantAffine.object (L.reducedKernelIdentityToIdentity D m hm)

def identityRightInvariantProjection : L.identityKernelObject D m ⟶
    L.identityRightInvariantObject D m hm :=
  RightInvariantAffine.projection (L.reducedKernelIdentityToIdentity D m hm)

/-- The right translation, with both projections. -/
def identityRightAction : L.identityKernelObject D m ⊗
    L.reducedKernelIdentityObject D m hm ⟶ L.identityKernelObject D m :=
  RightInvariantAffine.action (L.reducedKernelIdentityToIdentity D m hm)

theorem identityRightInvariantProjection_coordinates :
    NaiveOrthogonal.affineOverHomEquiv (L.identityRightInvariantRing D m hm)
      (L.identityKernelObject D m) (L.identityRightInvariantProjection D m hm) =
      (L.identityRightInvariantRing D m hm).val :=
  RightInvariantAffine.projection_coordinates _

theorem identityRightInvariantProjection_invariant :
    L.identityRightAction D m hm ≫ L.identityRightInvariantProjection D m hm =
      fst _ _ ≫ L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.projection_invariant _

/-- Same U⁰ lies in the unit fibre of the constructed affine map;
no converse kernel equality is claimed. -/
theorem identityRightInvariantProjection_subgroup_unit :
    L.reducedKernelIdentityToIdentity D m hm ≫ L.identityRightInvariantProjection D m hm =
      (1 : L.reducedKernelIdentityObject D m hm ⟶ L.identityKernelObject D m) ≫
        L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.subgroup_unit _

theorem identityRightInvariantProjection_all_test_cosets
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (g : X ⟶ L.identityKernelObject D m)
    (u : X ⟶ L.reducedKernelIdentityObject D m hm) :
    (g * (u ≫ L.reducedKernelIdentityToIdentity D m hm)) ≫
        L.identityRightInvariantProjection D m hm =
      g ≫ L.identityRightInvariantProjection D m hm :=
  RightInvariantAffine.projection_right_coset _ X g u

/-- Every affine target and invariant input map factors uniquely,
with the entire input equality; target coordinates are constructed internally. -/
theorem identityRightInvariant_existsUnique_factor
    (E : Over (NaiveOrthogonal.Base (A := κ))) [IsAffine E.left]
    (f : L.identityKernelObject D m ⟶ E)
    (hf : L.identityRightAction D m hm ≫ f = fst _ _ ≫ f) :
    ∃! q : L.identityRightInvariantObject D m hm ⟶ E,
      L.identityRightInvariantProjection D m hm ≫ q = f :=
  RightInvariantAffine.existsUnique_scheme_factor _ E f hf

/-- In particular every affine group target map killing U⁰ has
a unique scheme factor. No group structure on the affine source is assumed. -/
theorem identityRightInvariant_groupMap_existsUnique_scheme_factor
    (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E] [IsAffine E.left]
    (f : L.identityKernelObject D m ⟶ E) [IsMonHom f]
    (hf : L.reducedKernelIdentityToIdentity D m hm ≫ f = 1) :
    ∃! q : L.identityRightInvariantObject D m hm ⟶ E,
      L.identityRightInvariantProjection D m hm ≫ q = f :=
  RightInvariantAffine.existsUnique_group_map_factor _ f hf

/-- The represented Hom equivalence is source precomposition. -/
def identityRightInvariantHomEquiv
    (T : Type u) [CommRing T] [Algebra κ T] :
    (L.identityRightInvariantObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T) ≃
      {f : L.identityKernelObject D m ⟶ AffineEtaleReduction.affine (A := κ) T |
        L.identityRightAction D m hm ≫ f = fst _ _ ≫ f} :=
  RightInvariantAffine.homEquiv _

theorem identityRightInvariantHomEquiv_naturality
    {T S : Type u} [CommRing T] [Algebra κ T] [CommRing S] [Algebra κ S]
    (φ : S →ₐ[κ] T)
    (q : L.identityRightInvariantObject D m hm ⟶ AffineEtaleReduction.affine (A := κ) T) :
    (L.identityRightInvariantHomEquiv D m hm S (q ≫ AffineEtaleReduction.affineMap φ)).val =
      (L.identityRightInvariantHomEquiv D m hm T q).val ≫ AffineEtaleReduction.affineMap φ :=
  RightInvariantAffine.homEquiv_naturality _ φ q

/-- Phi restricted to retained Gtilde⁰. -/
def identityResidualMap : L.identityKernelObject D m ⟶ L.residualProductTarget D :=
  L.identityKernelInclusion D m ≫ L.residualProductMap D m hm
local instance invariantQuotientResidualHom : IsMonHom (L.identityResidualMap D m hm) :=
  CategoryTheory.instIsMonHomComp _ _

/-- The retained whole triangle and same phi kernel equation
derive the restricted map's unit value on U⁰. -/
theorem identityResidualMap_subgroup_unit :
    L.reducedKernelIdentityToIdentity D m hm ≫ L.identityResidualMap D m hm = 1 := by
  change L.reducedKernelIdentityToIdentity D m hm ≫
    L.identityKernelInclusion D m ≫ L.residualProductMap D m hm = 1
  rw [← Category.assoc, L.reducedKernelIdentityToIdentity_triangle,
    Category.assoc, L.residualReducedKernelSourceInclusion_identity, MonObj.comp_one]

theorem identityResidualMap_invariant :
    L.identityRightAction D m hm ≫ L.identityResidualMap D m hm =
      fst _ _ ≫ L.identityResidualMap D m hm :=
  RightInvariantAffine.invariant_of_group_map _ _ (L.identityResidualMap_subgroup_unit D m hm)

/-- The induced residual scheme map is constructed, without a factor
certificate. Group structure on its invariant affine source is not yet asserted. -/
def identityRightInvariantResidualFactor : L.identityRightInvariantObject D m hm ⟶
    L.residualProductTarget D :=
  Classical.choose (L.identityRightInvariant_existsUnique_factor D m hm
    (L.residualProductTarget D) (L.identityResidualMap D m hm)
    (L.identityResidualMap_invariant D m hm))

theorem identityRightInvariantResidualFactor_triangle :
    L.identityRightInvariantProjection D m hm ≫ L.identityRightInvariantResidualFactor D m hm =
      L.identityKernelInclusion D m ≫ L.residualProductMap D m hm :=
  (Classical.choose_spec (L.identityRightInvariant_existsUnique_factor D m hm
    (L.residualProductTarget D) (L.identityResidualMap D m hm)
    (L.identityResidualMap_invariant D m hm))).1

theorem identityRightInvariantResidualFactor_unique
    (q : L.identityRightInvariantObject D m hm ⟶ L.residualProductTarget D)
    (hq : L.identityRightInvariantProjection D m hm ≫ q =
      L.identityKernelInclusion D m ≫ L.residualProductMap D m hm) :
    q = L.identityRightInvariantResidualFactor D m hm :=
  (Classical.choose_spec (L.identityRightInvariant_existsUnique_factor D m hm
    (L.residualProductTarget D) (L.identityResidualMap D m hm)
    (L.identityResidualMap_invariant D m hm))).2 q hq

end LocalDensityMass.BasedLattice
