import LocalDensityMass.Geometry.Residual.HyperbolicResidualProductSquare
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup

/-! The restriction of the one-plane extension to the reduced kernels. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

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
local notation "Gₗ" => L.componentResidueObject D mL
local notation "Gₘ" => componentResidueObject M D mM
local notation "Hₗ" => L.residualProductTarget D
local notation "Hₘ" => residualProductTarget M D
local notation "Uₗ" => L.residualReducedKernelObject D mL hmL
local notation "Uₘ" h:max =>
  residualReducedKernelObject (n := n + 2 * 1) M D mM (by exact h)
local notation "ιₗ" => L.residualReducedKernelSourceInclusion D mL hmL
local notation "ιₘ" h:max =>
  residualReducedKernelSourceInclusion (A := A) (F := F) (κ := κ)
    (n := n + 2 * 1) M D mM h
local notation "extend" => L.hyperbolicResidueExtension D s mL mM hmL
local notation "φₗ" => L.residualProductMap D mL hmL
local notation "φₘ" h:max => residualProductMap (n := n + 2 * 1) M D mM (by exact h)

local instance hyperbolicSourceResidueGroup : GrpObj Gₗ := L.componentResidueGroupObject D mL
local instance hyperbolicTargetResidueGroup : GrpObj Gₘ := componentResidueGroupObject M D mM
local instance hyperbolicSourceResidualProductGroup : GrpObj Hₗ := L.residualProductGroup D
local instance hyperbolicTargetResidualProductGroup : GrpObj Hₘ := residualProductGroup M D

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
include hmL in
/-- The residual block map sends the unit to the unit on every scheme test. -/
theorem hyperbolicResidualProductBlockMap_one (hmM : terminalM)
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (1 : X ⟶ Hₗ) ≫ L.hyperbolicResidualProductBlockMap D s = (1 : X ⟶ Hₘ) := by
  letI := L.hyperbolicResidueExtension_isMonHom D s mL mM hmL
  letI := L.residualProductMap_isMonHom D mL hmL
  letI := residualProductMap_isMonHom (n := n + 2 * 1) M D mM (by exact hmM)
  have h := congrArg (fun f : Gₗ ⟶ Hₘ => (1 : X ⟶ Gₗ) ≫ f)
    (L.hyperbolicResidualProductMap_square D s mL mM hmL hmM)
  simpa only [← Category.assoc, MonObj.one_comp] using h.symm

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The full image of the reduced kernel belongs to the target unit fibre. -/
private def hyperbolicReducedKernelPoint (hmM : terminalM) :
    (residualProductPointHom (n := n + 2 * 1) M D mM (by exact hmM) Uₗ).ker := by
  refine ⟨ιₗ ≫ extend, ?_⟩
  change (ιₗ ≫ extend) ≫ φₘ hmM = (1 : Uₗ ⟶ Hₘ)
  rw [Category.assoc, L.hyperbolicResidualProductMap_square D s mL mM hmL hmM,
    ← Category.assoc, L.residualReducedKernelSourceInclusion_identity D mL hmL]
  exact L.hyperbolicResidualProductBlockMap_one D s mL mM hmL hmM Uₗ

local instance hyperbolicSourceKernelReduced : IsReduced (Uₗ).left := (L.residualReducedKernel_geometry D mL hmL).2.2

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- Extension by the plane identity restricts to the literal reduced kernels. -/
def hyperbolicReducedKernelMap (hmM : terminalM) : Uₗ ⟶ Uₘ hmM := by
  letI : GrpObj (Uₘ hmM) := residualReducedKernelGroup (n := n + 2 * 1) M D mM (by exact hmM)
  exact (residualReducedKernelPointsMulEquiv (n := n + 2 * 1) M D mM (by exact hmM) Uₗ).symm
    (L.hyperbolicReducedKernelPoint D s mL mM hmL hmM)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The restriction has the ambient inclusion triangle. -/
theorem hyperbolicReducedKernelMap_inclusion (hmM : terminalM) :
    L.hyperbolicReducedKernelMap D s mL mM hmL hmM ≫ ιₘ hmM = ιₗ ≫ extend := by
  letI : GrpObj (Uₘ hmM) := residualReducedKernelGroup (n := n + 2 * 1) M D mM (by exact hmM)
  let f := residualReducedKernelPointsMulEquiv (n := n + 2 * 1) M D mM (by exact hmM) Uₗ
  let p := L.hyperbolicReducedKernelPoint D s mL mM hmL hmM
  change f.symm p ≫ ιₘ hmM = p.val
  have hp : f (f.symm p) = p := MulEquiv.apply_symm_apply f p
  exact (residualReducedKernelPointsMulEquiv_apply (n := n + 2 * 1)
    M D mM (by exact hmM) Uₗ (f.symm p)).symm.trans
      (congrArg Subtype.val hp)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The reduced-kernel restriction preserves the group laws. -/
theorem hyperbolicReducedKernelMap_isMonHom (hmM : terminalM) :
    letI := L.residualReducedKernelGroup D mL hmL
    letI := residualReducedKernelGroup (n := n + 2 * 1) M D mM (by exact hmM)
    IsMonHom (L.hyperbolicReducedKernelMap D s mL mM hmL hmM) := by
  letI := L.residualReducedKernelGroup D mL hmL
  letI := residualReducedKernelGroup (n := n + 2 * 1) M D mM (by exact hmM)
  letI := L.residualReducedKernelSourceInclusion_isMonHom D mL hmL
  letI := residualReducedKernelSourceInclusion_isMonHom (n := n + 2 * 1) M D mM (by exact hmM)
  letI := L.hyperbolicResidueExtension_isMonHom D s mL mM hmL
  letI := residualReducedKernelSourceInclusion_closed (n := n + 2 * 1) M D mM (by exact hmM)
  letI : Mono (ιₘ hmM) := Over.mono_of_mono_left _
  exact GroupSchemeKernel.factor_isMonHom (ιₘ hmM) (ιₗ ≫ extend)
    (L.hyperbolicReducedKernelMap D s mL mM hmL hmM)
    (L.hyperbolicReducedKernelMap_inclusion D s mL mM hmL hmM)

end LocalDensityMass.BasedLattice
