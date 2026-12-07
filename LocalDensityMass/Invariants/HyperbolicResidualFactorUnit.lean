import LocalDensityMass.Invariants.HyperbolicReducedKernelLinear
import LocalDensityMass.Invariants.HyperbolicResidueEvaluation

/-! Preservation of the quadratic factor unit under an integral isometry. -/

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
set_option maxHeartbeats 1300000 in
/-- Integral transport sends the unit of each full quadratic factor to the unit. -/
theorem integralIsometry_residueIso_fullFactorUnit (i : ℕ)
    (X : XBase) (p : X ⟶ Res(L, j)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D j
    letI := M.componentResidueRingAlgebra D k
    let fL := BasedLattice.residueQuadraticMap (A := A) (F := F) (κ := κ) (n := n)
      L D j (by exact hj) i
    let fM := BasedLattice.residueQuadraticMap (A := A) (F := F) (κ := κ) (n := m)
      M D k (by exact hk) i
    letI := L.residualQuadraticGroup D i
    letI := M.residualQuadraticGroup D i
    let s : Res(L, j) ⟶ Res(M, k) := (integralIsometry_residueIso D L e j k hj hk).hom
    p ≫ fL = 1 → (p ≫ s) ≫ fM = 1 := by
  let T := NaiveOrthogonal.globalRing X
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D j
  letI := M.componentResidueRingAlgebra D k
  let sL := BasedLattice.residueQuadraticMap (A := A) (F := F) (κ := κ) (n := n)
      L D j (by exact hj) i
  let sM := BasedLattice.residueQuadraticMap (A := A) (F := F) (κ := κ) (n := m)
      M D k (by exact hk) i
  letI := L.residualQuadraticGroup D i
  letI := M.residualQuadraticGroup D i
  let s : Res(L, j) ⟶ Res(M, k) := (integralIsometry_residueIso D L e j k hj hk).hom
  let q : X ⟶ Res(M, k) := p ≫ s
  change p ≫ sL = 1 → q ≫ sM = 1
  intro hp
  let left : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] L.Residual D i) :=
    residueQuadraticSchemeAction D L i X (p ≫ sL)
  let right : (T ⊗[κ] M.Residual D i) ≃ₗ[T] (T ⊗[κ] M.Residual D i) :=
    residueQuadraticSchemeAction D M i X (q ≫ sM)
  let b : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] M.Residual D i) :=
    (e.residualEquiv D i).baseChange κ T _ _
  have hLeft : left = LinearEquiv.refl T (T ⊗[κ] L.Residual D i) :=
    (residueQuadraticSourceAction_eq_refl_iff D L i j hj X p).mpr hp
  have hL := residueQuadraticSourceAction_eq_testAction D L j hj i X p
  have hM := residueQuadraticSourceAction_eq_testAction D M k hk i X q
  have hIntertwines (z : T ⊗[κ] L.Residual D i) : right (b z) = b (left z) := by
    change residueQuadraticSchemeAction D M i X (q ≫ sM) (b z) =
      b (residueQuadraticSchemeAction D L i X (p ≫ sL) z)
    rw [hL, hM]
    exact integralIsometry_residueIso_testAction D L e j k hj hk i X p z
  have hRight : right = LinearEquiv.refl T (T ⊗[κ] M.Residual D i) := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨z, rfl⟩ := b.surjective y
    calc
      right (b z) = b (left z) := hIntertwines z
      _ = (LinearEquiv.refl T (T ⊗[κ] M.Residual D i)) (b z) := by
        simp only [hLeft, LinearEquiv.refl_apply]
  exact (residueQuadraticSourceAction_eq_refl_iff D M i k hk X q).mp hRight

end Preservation

end LocalDensityMass.Manuscript.Section07
