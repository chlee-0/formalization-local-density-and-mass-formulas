import LocalDensityMass.Geometry.Kernel.SchemeKernel.HyperbolicReducedKernelMap
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMapCore
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGroupQuotient

/-! The maps on the component groups under one-plane extension. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

local notation "M" => multiHyperbolicSum (k := 1) D L (fun _ : Fin 1 => s)
local notation "terminalM" => geometricDilatationStage_identityDefect M D 0 ≤ mM
local notation "Cₗ" => L.componentTargetObject D mL
local notation "Cₘ" => componentTargetObject (n := n + 2 * 1) M D mM
local notation "Pₗ" => L.reducedKernelComponentInvariantScheme D mL hmL
local notation "Pₘ" h:max =>
  reducedKernelComponentInvariantScheme (n := n + 2 * 1) M D mM h
local notation "aₗ" => L.residueComponentGroupMap D mL
local notation "aₘ" => residueComponentGroupMap (n := n + 2 * 1) M D mM
local notation "pₗ" => L.reducedKernelComponentProjection D mL hmL
local notation "pₘ" h:max => reducedKernelComponentProjection (n := n + 2 * 1) M D mM h
local notation "bₗ" => L.reducedKernelComponentsToAmbient D mL hmL
local notation "bₘ" h:max => reducedKernelComponentsToAmbient (n := n + 2 * 1) M D mM h
local notation "jₗ" => L.residualReducedKernelSourceInclusion D mL hmL
local notation "jₘ" h:max => residualReducedKernelSourceInclusion (n := n + 2 * 1) M D mM h
local notation "extend" => L.hyperbolicResidueExtension D s mL mM hmL
local notation "restrict" h:max => L.hyperbolicReducedKernelMap D s mL mM hmL h

set_option maxRecDepth 1024
set_option maxHeartbeats 800000

private theorem hyperbolicReducedKernelComponentFactor (hmM : terminalM) :
    letI := L.reducedKernelComponentTargetGroup D mL hmL
    letI := reducedKernelComponentTargetGroup (n := n + 2 * 1) M D mM hmM
    ∃! f : Pₗ ⟶ Pₘ hmM, pₗ ≫ f = restrict hmM ≫ pₘ hmM ∧ IsMonHom f := by
  letI := L.universalReducedGroup D mL hmL
  letI := residualReducedKernelGroup (n := n + 2 * 1) M D mM (by exact hmM)
  letI := L.hyperbolicReducedKernelMap_isMonHom D s mL mM hmL hmM
  let T := reducedKernelComponentInvariantAlgebra (n := n + 2 * 1) M D mM hmM
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) T) :=
    reducedKernelComponentTargetGroup (n := n + 2 * 1) M D mM (by exact hmM)
  let hT := reducedKernelComponentInvariant_finiteEtale (n := n + 2 * 1) M D mM hmM
  letI : Module.Finite κ T := hT.1
  letI : Algebra.Etale κ T := hT.2
  let projection : residualReducedKernelObject (n := n + 2 * 1) M D mM hmM ⟶
      AffineEtaleReduction.affine (A := κ) T := pₘ hmM
  letI : IsMonHom projection :=
    reducedKernelComponentProjection_isMonHom (n := n + 2 * 1) M D mM (by exact hmM)
  let f := restrict hmM ≫ projection
  letI : IsMonHom f := CategoryTheory.instIsMonHomComp (restrict hmM) projection
  exact L.reducedKernelComponentAffine_group_existsUnique (T := T) D mL hmL f

/-- Extension by the plane identity induces a map on the reduced-kernel components. -/
def hyperbolicReducedKernelComponentMap (hmM : terminalM) : Pₗ ⟶ Pₘ hmM :=
  Classical.choose (L.hyperbolicReducedKernelComponentFactor D s mL mM hmL hmM)

theorem hyperbolicReducedKernelComponentMap_triangle (hmM : terminalM) :
    pₗ ≫ L.hyperbolicReducedKernelComponentMap D s mL mM hmL hmM =
      restrict hmM ≫ pₘ hmM :=
  (Classical.choose_spec (L.hyperbolicReducedKernelComponentFactor D s mL mM hmL hmM)).1.1

theorem hyperbolicReducedKernelComponentMap_isMonHom (hmM : terminalM) :
    letI := L.reducedKernelComponentTargetGroup D mL hmL
    letI := reducedKernelComponentTargetGroup (n := n + 2 * 1) M D mM hmM
    IsMonHom (L.hyperbolicReducedKernelComponentMap D s mL mM hmL hmM) :=
  (Classical.choose_spec (L.hyperbolicReducedKernelComponentFactor D s mL mM hmL hmM)).1.2

private theorem hyperbolicAmbientComponentFactor :
    letI := L.componentTargetGroup D mL
    letI := componentTargetGroup (n := n + 2 * 1) M D mM
    ∃! f : Cₗ ⟶ Cₘ, aₗ ≫ f = extend ≫ aₘ ∧ IsMonHom f := by
  letI := L.componentResidueGroupObject D mL
  letI := componentResidueGroupObject (n := n + 2 * 1) M D mM
  letI := L.hyperbolicResidueExtension_isMonHom D s mL mM hmL
  let T := invariantComponentAlgebra (n := n + 2 * 1) M D mM
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) T) :=
    componentTargetGroup (n := n + 2 * 1) M D mM
  let hT := invariantComponentAlgebra_finiteEtale (n := n + 2 * 1) M D mM
  letI : Module.Finite κ T := hT.1
  letI : Algebra.Etale κ T := hT.2
  let projection : componentResidueObject (n := n + 2 * 1) M D mM ⟶
      AffineEtaleReduction.affine (A := κ) T := aₘ
  letI : IsMonHom projection :=
    residueComponentGroupMap_isMonHom (n := n + 2 * 1) M D mM
  exact L.residueFiniteEtale_groupHom_existsUnique D mL T (extend ≫ projection)
    (CategoryTheory.instIsMonHomComp extend projection)

include hmL in
/-- Extension by the plane identity induces a map on the ambient components. -/
def hyperbolicAmbientComponentMap : Cₗ ⟶ Cₘ :=
  Classical.choose (L.hyperbolicAmbientComponentFactor D s mL mM hmL)

theorem hyperbolicAmbientComponentMap_triangle :
    aₗ ≫ L.hyperbolicAmbientComponentMap D s mL mM hmL = extend ≫ aₘ :=
  (Classical.choose_spec (L.hyperbolicAmbientComponentFactor D s mL mM hmL)).1.1

theorem hyperbolicAmbientComponentMap_isMonHom :
    letI := L.componentTargetGroup D mL
    letI := componentTargetGroup (n := n + 2 * 1) M D mM
    IsMonHom (L.hyperbolicAmbientComponentMap D s mL mM hmL) :=
  (Classical.choose_spec (L.hyperbolicAmbientComponentFactor D s mL mM hmL)).1.2

/-- The induced maps commute with the arrows from kernel to ambient components. -/
theorem hyperbolicComponentMap_square (hmM : terminalM) :
    L.hyperbolicReducedKernelComponentMap D s mL mM hmL hmM ≫ bₘ hmM =
      bₗ ≫ L.hyperbolicAmbientComponentMap D s mL mM hmL := by
  let u := L.hyperbolicReducedKernelComponentMap D s mL mM hmL hmM
  let g := L.hyperbolicAmbientComponentMap D s mL mM hmL
  let p := pₗ
  letI : Flat p.left := L.reducedKernelComponentProjection_flat D mL hmL
  letI : Surjective p.left := L.reducedKernelComponentProjection_surjective D mL hmL
  letI : Epi p.left := Flat.epi_of_flat_of_surjective p.left
  letI : Epi p := Over.epi_of_epi_left p
  apply (cancel_epi p).mp
  calc
    pₗ ≫ (u ≫ bₘ hmM) = restrict hmM ≫ (pₘ hmM ≫ bₘ hmM) := by
      rw [← Category.assoc, L.hyperbolicReducedKernelComponentMap_triangle D s mL mM hmL hmM,
        Category.assoc]
    _ = restrict hmM ≫ (jₘ hmM ≫ aₘ) := by
      rw [reducedKernelComponentsToAmbient_triangle (n := n + 2 * 1) M D mM hmM]
      rfl
    _ = jₗ ≫ (extend ≫ aₘ) := by
      rw [← Category.assoc, L.hyperbolicReducedKernelMap_inclusion D s mL mM hmL hmM,
        Category.assoc]
    _ = (jₗ ≫ aₗ) ≫ g := by
      rw [← L.hyperbolicAmbientComponentMap_triangle D s mL mM hmL, ← Category.assoc]
    _ = pₗ ≫ (bₗ ≫ g) := by
      rw [← Category.assoc, L.reducedKernelComponentsToAmbient_triangle D mL hmL]
      rfl

end LocalDensityMass.BasedLattice
