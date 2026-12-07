import LocalDensityMass.Invariants.HyperbolicReducedKernelTransport

/-! Isomorphism of the reduced kernels at independent terminal stages. -/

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

local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))

variable (e : L.IntegralIsometry M)
    (j k : ℕ) (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j)
    (hk : M.geometricDilatationStage_identityDefect D 0 ≤ k)

local notation "Uₗ" => L.residualReducedKernelObject D j hj
local notation "Uₘ" => M.residualReducedKernelObject D k hk
local notation "inclL" => L.residualReducedKernelSourceInclusion D j hj
local notation "inclM" => M.residualReducedKernelSourceInclusion D k hk
local notation "s" => integralIsometry_residueIso D L e j k hj hk

set_option maxHeartbeats 1000000 in
/-- The two lifts give an isomorphism of the reduced kernels. -/
def integralIsometry_reducedKernelIso :
    let U : XBase := Uₗ
    let V : XBase := Uₘ
    U ≅ V := by
  let U : XBase := Uₗ
  let V : XBase := Uₘ
  let f : U ⟶ V := integralIsometry_reducedKernelMap D L e j k hj hk
  let g : V ⟶ U := integralIsometry_reducedKernelMap D M e.symm k j hk hj
  have hf : f ≫ inclM = inclL ≫ (s).hom :=
    integralIsometry_reducedKernelMap_inclusion D L e j k hj hk
  have hg : g ≫ inclL = inclM ≫ (s).inv := by
    calc
      g ≫ inclL = inclM ≫ (integralIsometry_residueIso D M e.symm k j hk hj).hom :=
        integralIsometry_reducedKernelMap_inclusion D M e.symm k j hk hj
      _ = inclM ≫ (s).inv := by rw [integralIsometry_residueIso_inv D L e j k hj hk]
  refine { hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · letI := L.residualReducedKernelSourceInclusion_closed D j hj
    letI : Mono inclL := Over.mono_of_mono_left _
    apply (cancel_mono inclL).mp
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · letI := M.residualReducedKernelSourceInclusion_closed D k hk
    letI : Mono inclM := Over.mono_of_mono_left _
    apply (cancel_mono inclM).mp
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- The reduced-kernel group operation is preserved. -/
theorem integralIsometry_reducedKernelIso_isMonHom :
    letI := L.residualReducedKernelGroup D j hj
    letI := M.residualReducedKernelGroup D k hk
    let f : Uₗ ⟶ Uₘ := (integralIsometry_reducedKernelIso D L e j k hj hk).hom
    IsMonHom f := by
  letI := L.residualReducedKernelGroup D j hj
  letI := M.residualReducedKernelGroup D k hk
  letI := L.componentResidueGroupObject D j
  letI := M.componentResidueGroupObject D k
  letI := L.residualReducedKernelSourceInclusion_isMonHom D j hj
  letI := M.residualReducedKernelSourceInclusion_isMonHom D k hk
  letI := integralIsometry_residueIso_isMonHom D L e j k hj hk
  letI := M.residualReducedKernelSourceInclusion_closed D k hk
  letI : Mono inclM := Over.mono_of_mono_left _
  change IsMonHom (integralIsometry_reducedKernelMap D L e j k hj hk)
  exact GroupSchemeKernel.factor_isMonHom inclM (inclL ≫ (s).hom)
    (integralIsometry_reducedKernelMap D L e j k hj hk)
    (integralIsometry_reducedKernelMap_inclusion D L e j k hj hk)

end LocalDensityMass.Manuscript.Section07
