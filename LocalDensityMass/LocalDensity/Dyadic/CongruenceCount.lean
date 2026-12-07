import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.LocalDensity.Basic.CongruenceCount

/-! The common Gram congruence count specializes to the dyadic one. -/

noncomputable section

namespace LocalDensity.Dyadic

open LocalDensityMass (BasedLattice DyadicBase)

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) {n : ℕ} (L : BasedLattice A F n)

/-- Both solution types carry the same matrix and the same Gram equation. -/
def congruenceSolutionsEquiv (k : ℕ) :
    LocalDensity.CongruenceSolutions D.uniformizer L.gram k ≃
      LocalDensityMass.CongruenceSolutions D L k :=
  Equiv.refl _

@[simp] theorem congruenceSolutionsEquiv_apply_val (k : ℕ)
    (X : LocalDensity.CongruenceSolutions D.uniformizer L.gram k) :
    (congruenceSolutionsEquiv D L k X).val = X.val :=
  rfl

theorem congruenceCount_eq (k : ℕ) :
    LocalDensity.congruenceCount D.uniformizer L.gram k =
      LocalDensityMass.congruenceCount D L k :=
  Nat.card_congr (congruenceSolutionsEquiv D L k)

theorem unhalvedDensitySequence_eq (k : ℕ) :
    LocalDensity.unhalvedDensitySequence D.uniformizer L.gram κ k =
      LocalDensityMass.unhalvedDensitySequence D L k :=
  rfl

theorem densitySequence_eq (k : ℕ) :
    LocalDensity.densitySequence D.uniformizer L.gram κ k =
      LocalDensityMass.densitySequence D L k :=
  rfl

theorem hasLocalDensity_iff (β : ℝ) :
    LocalDensity.HasLocalDensity D.uniformizer L.gram κ β ↔
      LocalDensityMass.HasLocalDensity D L β :=
  Iff.rfl

end LocalDensity.Dyadic
