import LocalDensityMass.Invariants.HyperbolicResidualKernelPreservation

/-! Reduced-kernel lifts of integral isometries at independent stages. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n m : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) {M : BasedLattice A F m}

local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))

variable (e : L.IntegralIsometry M)
    (j k : ℕ) (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j)
    (hk : M.geometricDilatationStage_identityDefect D 0 ≤ k)

local notation "Uₗ" => L.residualReducedKernelObject D j hj
local notation "Uₘ" => M.residualReducedKernelObject D k hk
local notation "inclL" => L.residualReducedKernelSourceInclusion D j hj
local notation "inclM" => M.residualReducedKernelSourceInclusion D k hk
local notation "s" => integralIsometry_residueIso D L e j k hj hk

set_option maxHeartbeats 350000 in
private theorem reducedKernelSourceGlobalReduced :
    let U : XBase := Uₗ
    _root_.IsReduced (NaiveOrthogonal.globalRing U) := by
  let U : XBase := Uₗ
  have geometry : IsAffine U.left ∧ LocallyOfFiniteType U.hom ∧ IsReduced U.left :=
    L.residualReducedKernel_geometry D j hj
  letI : IsReduced U.left := geometry.2.2
  exact inferInstance

set_option maxHeartbeats 1000000 in
private theorem integralIsometry_reducedKernelPoint_comp :
    letI := M.residualProductGroup D
    let f : Uₗ ⟶ Res(M, k) := inclL ≫ (s).hom
    f ≫ M.residualProductMap D k hk = 1 := by
  letI := M.residualProductGroup D
  exact integralIsometry_residueIso_kernelPoint D L e j k hj hk Uₗ inclL
    (L.residualReducedKernelSourceInclusion_identity D j hj)

set_option maxHeartbeats 1000000 in
include e in
/-- The reduced-kernel lift of the residue isometry. -/
def integralIsometry_reducedKernelMap :
    let U : XBase := Uₗ
    let V : XBase := Uₘ
    U ⟶ V := by
  let U : XBase := Uₗ
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing U) :=
    reducedKernelSourceGlobalReduced D L j hj
  letI := M.componentResidueGroupObject D k
  letI := M.residualProductGroup D
  letI := M.residualReducedKernelGroup D k hk
  let f := M.residualReducedKernelPointsMulEquiv D k hk U
  exact f.symm ⟨inclL ≫ (s).hom, integralIsometry_reducedKernelPoint_comp D L e j k hj hk⟩

set_option maxHeartbeats 1000000 in
/-- The reduced-kernel lift lies over the residue isometry. -/
theorem integralIsometry_reducedKernelMap_inclusion :
    let U : XBase := Uₗ
    let V : XBase := Uₘ
    let f : U ⟶ V := integralIsometry_reducedKernelMap D L e j k hj hk
    f ≫ inclM = inclL ≫ (s).hom := by
  let U : XBase := Uₗ
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing U) :=
    reducedKernelSourceGlobalReduced D L j hj
  letI := M.componentResidueGroupObject D k
  letI := M.residualProductGroup D
  letI := M.residualReducedKernelGroup D k hk
  let f := M.residualReducedKernelPointsMulEquiv D k hk U
  let p : (M.residualProductPointHom D k hk U).ker :=
    ⟨inclL ≫ (s).hom, integralIsometry_reducedKernelPoint_comp D L e j k hj hk⟩
  change f.symm p ≫ inclM = p.val
  exact (M.residualReducedKernelPointsMulEquiv_apply D k hk U (f.symm p)).symm.trans
    (congrArg Subtype.val (f.apply_symm_apply p))

end LocalDensityMass.Manuscript.Section07
