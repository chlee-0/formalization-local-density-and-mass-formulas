import LocalDensityMass.Foundations.LatticeTheory.IntegralFixedCoefficients
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The top exterior power of the same model's relative Kähler module.
The existing integral invariant frame constructs a generator. This does not
identify the ambient density form, its determinant ratio, or its measure. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier
  (L.geometricDilatationStage D m)
local notation "d" => n * (n - 1) / 2

private def topIndex (r : ℕ) : Set.powersetCard (Fin r) r :=
  ⟨Finset.univ, by simp⟩

private theorem topIndex_unique (r : ℕ) (s : Set.powersetCard (Fin r) r) :
    s = topIndex r := by
  apply Subtype.ext
  exact s.val.eq_univ_of_card (by simpa using s.property)

/-- The top differential is a wedge in Ω[B/A], not a functional on Ω[B/A]. -/
def integralInvariantTopForm : ⋀[B]^d Ω[B⁄A] :=
  (L.integralInvariantBasis D m hm).exteriorPower d (topIndex d)

/-- The integral invariant frame gives a normalized coordinate on its top line. -/
def integralInvariantTopCoordinate : (⋀[B]^d Ω[B⁄A]) →ₗ[B] B :=
  ((L.integralInvariantBasis D m hm).exteriorPower d).coord (topIndex d)

/-- The constructed top form has coordinate one, including the empty wedge. -/
theorem integralInvariantTopCoordinate_form :
    L.integralInvariantTopCoordinate D m hm
      (L.integralInvariantTopForm D m hm) = 1 := by
  simp [integralInvariantTopCoordinate, integralInvariantTopForm,
    Module.Basis.coord_apply]

/-- This is a generator of the entire relative top exterior power over the same model. -/
theorem integralInvariantTopForm_span :
    Submodule.span B {L.integralInvariantTopForm D m hm} = ⊤ := by
  let b := (L.integralInvariantBasis D m hm).exteriorPower d
  have hr : Set.range b = {L.integralInvariantTopForm D m hm} := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact congrArg b (topIndex_unique d s)
    · intro hz
      exact ⟨topIndex d, hz.symm⟩
  rw [← hr]
  exact b.span_eq

/-- Every top differential has one scalar coefficient in this integral frame. -/
theorem integralInvariantTopForm_expansion (formValue : ⋀[B]^d Ω[B⁄A]) :
    L.integralInvariantTopCoordinate D m hm formValue •
      L.integralInvariantTopForm D m hm = formValue := by
  have hform : formValue ∈ Submodule.span B {L.integralInvariantTopForm D m hm} := by
    rw [L.integralInvariantTopForm_span D m hm]
    trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hform
  rw [← ha, map_smul, L.integralInvariantTopCoordinate_form D m hm, smul_eq_mul,
    mul_one]

end LocalDensityMass.BasedLattice
