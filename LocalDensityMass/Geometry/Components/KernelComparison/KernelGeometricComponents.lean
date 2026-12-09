import LocalDensityMass.Geometry.Components.KernelComparison.GeometricComponentComparison
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModel
import LocalDensityMass.Geometry.Components.KernelComparison.ResidualKernelComponents

/-! Split geometric component group schemes of same full phi
kernel and U. These models are over the specified algebraically closed
receiving field; residue field descent is a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits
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
local instance componentModelFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance componentModelReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance componentModelFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance componentModelFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance componentModelReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance componentModelReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]

/-- True geometric field fibre of same full categorical phi kernel. -/
abbrev kernelComponentFibre :=
  (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.residualKernelObject D m hm)

/-- True geometric field fibre of same reduced kernel U. -/
abbrev reducedKernelComponentFibre :=
  (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.residualReducedKernelObject D m hm)

local instance fullFibreAffine : IsAffine (L.kernelComponentFibre D m hm K).left :=
  (GeometricComponentModel.field_geometry (K := K) (L.residualKernelObject D m hm)).1
local instance fullFibreFinite : LocallyOfFiniteType (L.kernelComponentFibre D m hm K).hom :=
  (GeometricComponentModel.field_geometry (K := K) (L.residualKernelObject D m hm)).2
local instance reducedFibreAffine : IsAffine (L.reducedKernelComponentFibre D m hm K).left :=
  (GeometricComponentModel.field_geometry (K := K) (L.residualReducedKernelObject D m hm)).1
local instance reducedFibreFinite : LocallyOfFiniteType (L.reducedKernelComponentFibre D m hm K).hom :=
  (GeometricComponentModel.field_geometry (K := K) (L.residualReducedKernelObject D m hm)).2

/-- Finite-etale split geometric component group scheme of ker(phi). -/
abbrev kernelGeometricComponentScheme :=
  GeometricComponentModel.target (L.kernelComponentFibre D m hm K)

/-- Finite-etale split geometric component group scheme of U. -/
abbrev reducedKernelGeometricComponentScheme :=
  GeometricComponentModel.target (L.reducedKernelComponentFibre D m hm K)

def kernelGeometricComponentProjection : L.kernelComponentFibre D m hm K ⟶
    L.kernelGeometricComponentScheme D m hm K :=
  GeometricComponentModel.projection _

def reducedKernelGeometricComponentProjection : L.reducedKernelComponentFibre D m hm K ⟶
    L.reducedKernelGeometricComponentScheme D m hm K :=
  GeometricComponentModel.projection _

/-- Full kernel supplies its target geometry, group law,
surjectivity and exact connected-component fibres. -/
theorem kernelGeometricComponent_model :
    IsFinite (L.kernelGeometricComponentScheme D m hm K).hom ∧
    Algebra.Etale K (GeometricComponentModel.Labels (L.kernelComponentFibre D m hm K) → K) ∧
    IsMonHom (L.kernelGeometricComponentProjection D m hm K) ∧
    Function.Surjective (L.kernelGeometricComponentProjection D m hm K).left ∧
    ∀ x y, (L.kernelGeometricComponentProjection D m hm K).left x =
        (L.kernelGeometricComponentProjection D m hm K).left y ↔
      ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ⟨GeometricComponentModel.target_finite _,GeometricComponentModel.target_etale _,
    GeometricComponentModel.projection_isMonHom _,GeometricComponentModel.projection_surjective _,
    GeometricComponentModel.projection_fibres _⟩

/-- Same U constructs its split group scheme and exact fibres. -/
theorem reducedKernelGeometricComponent_model :
    IsFinite (L.reducedKernelGeometricComponentScheme D m hm K).hom ∧
    Algebra.Etale K (GeometricComponentModel.Labels (L.reducedKernelComponentFibre D m hm K) → K) ∧
    IsMonHom (L.reducedKernelGeometricComponentProjection D m hm K) ∧
    Function.Surjective (L.reducedKernelGeometricComponentProjection D m hm K).left ∧
    ∀ x y, (L.reducedKernelGeometricComponentProjection D m hm K).left x =
        (L.reducedKernelGeometricComponentProjection D m hm K).left y ↔
      ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ⟨GeometricComponentModel.target_finite _,GeometricComponentModel.target_etale _,
    GeometricComponentModel.projection_isMonHom _,GeometricComponentModel.projection_surjective _,
    GeometricComponentModel.projection_fibres _⟩

/-- Every finite-etale geometric group target factors uniquely through full-kernel component scheme, as a scheme group map. -/
theorem kernelGeometricComponent_universal {B : Type u} [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.Etale K B]
    [GrpObj (AffineEtaleReduction.affine (A := K) B)]
    (f : L.kernelComponentFibre D m hm K ⟶ AffineEtaleReduction.affine (A := K) B)
    [IsMonHom f] :
    ∃! g : L.kernelGeometricComponentScheme D m hm K ⟶ AffineEtaleReduction.affine (A := K) B,
      L.kernelGeometricComponentProjection D m hm K ≫ g = f ∧ IsMonHom g :=
  GeometricComponentModel.group_existsUnique_factor _ f

/-- Every finite-etale geometric group target factors uniquely through U component scheme, without a component-quotient witness. -/
theorem reducedKernelGeometricComponent_universal {B : Type u} [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.Etale K B]
    [GrpObj (AffineEtaleReduction.affine (A := K) B)]
    (f : L.reducedKernelComponentFibre D m hm K ⟶ AffineEtaleReduction.affine (A := K) B)
    [IsMonHom f] :
    ∃! g : L.reducedKernelGeometricComponentScheme D m hm K ⟶ AffineEtaleReduction.affine (A := K) B,
      L.reducedKernelGeometricComponentProjection D m hm K ≫ g = f ∧ IsMonHom g :=
  GeometricComponentModel.group_existsUnique_factor _ f

/-- Geometric component scheme isomorphism for same U/full
kernel, constructed from their component group equivalence. -/
def kernelGeometricComponentIso : L.reducedKernelGeometricComponentScheme D m hm K ≅
    L.kernelGeometricComponentScheme D m hm K :=
  GeometricComponentModel.labelIso _ _
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm K)

omit [IsAlgClosed K] in
theorem kernelGeometricComponentIso_isMonHom :
    IsMonHom (L.kernelGeometricComponentIso D m hm K).hom :=
  GeometricComponentModel.labelIso_isMonHom _ _ _

/-- The entire pulled-back reduction/triangle, over the
specified receiving field, rather than a relabelled point diagram. -/
theorem kernelGeometricComponentIso_triangle :
    L.reducedKernelGeometricComponentProjection D m hm K ≫
        (L.kernelGeometricComponentIso D m hm K).hom =
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.residualReducedKernelInclusion D m hm) ≫
          L.kernelGeometricComponentProjection D m hm K := by
  apply GeometricComponentModel.labelIso_triangle
  intro p
  exact L.residualReducedKernelFieldComponentsMulEquiv_projection D m hm K p

end LocalDensityMass.BasedLattice
