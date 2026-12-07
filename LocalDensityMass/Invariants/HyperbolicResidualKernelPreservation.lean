import LocalDensityMass.Invariants.HyperbolicResidualFactorUnit
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelCoordinates

/-! Preservation of the product kernel under an integral isometry. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] originalResidualModule originalResidualTower

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))

section Preservation

variable {m : ℕ} {M : BasedLattice A F m} (e : L.IntegralIsometry M)
    (j k : ℕ) (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j)
    (hk : M.geometricDilatationStage_identityDefect D 0 ≤ k)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1600000 in
/-- Transport preserves membership in the product kernel on every scheme test. -/
theorem integralIsometry_residueIso_kernelPoint (X : XBase) (p : X ⟶ Res(L, j)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D j
    letI := M.componentResidueRingAlgebra D k
    let phiL := BasedLattice.residualProductMap (A := A) (F := F) (κ := κ) (n := n)
      L D j (by exact hj)
    let phiM := BasedLattice.residualProductMap (A := A) (F := F) (κ := κ) (n := m)
      M D k (by exact hk)
    letI := L.residualProductGroup D
    letI := M.residualProductGroup D
    let s : Res(L, j) ⟶ Res(M, k) := (integralIsometry_residueIso D L e j k hj hk).hom
    p ≫ phiL = 1 → (p ≫ s) ≫ phiM = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D j
  letI := M.componentResidueRingAlgebra D k
  letI : Algebra (L.geometricDilatationStage D j).carrier (L.componentResidueRing D j) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra (M.geometricDilatationStage D k).carrier (M.componentResidueRing D k) :=
    Algebra.TensorProduct.rightAlgebra
  let phiL := BasedLattice.residualProductMap (A := A) (F := F) (κ := κ) (n := n)
    L D j (by exact hj)
  let phiM := BasedLattice.residualProductMap (A := A) (F := F) (κ := κ) (n := m)
    M D k (by exact hk)
  letI := L.componentResidueGroupObject D j
  letI := M.componentResidueGroupObject D k
  letI := L.residualProductGroup D
  letI := M.residualProductGroup D
  let s : Res(L, j) ⟶ Res(M, k) := (integralIsometry_residueIso D L e j k hj hk).hom
  let q : X ⟶ Res(M, k) := p ≫ s
  change p ≫ phiL = 1 → q ≫ phiM = 1
  intro hp
  have hSource := (L.residualKernelPoint_iff_full D j hj X p).mp hp
  refine (M.residualKernelPoint_iff_full D k hk X q).mpr ?_
  intro i
  exact integralIsometry_residueIso_fullFactorUnit D L e j k hj hk i X p (hSource i)

end Preservation

end LocalDensityMass.Manuscript.Section07
