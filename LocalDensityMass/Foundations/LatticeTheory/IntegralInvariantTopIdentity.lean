import LocalDensityMass.Foundations.LatticeTheory.IntegralIdentitySpecialization
import LocalDensityMass.Foundations.LatticeTheory.IntegralInvariantTopForm
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-! Counit specialization of the relative top exterior power.
This uses the balanced tensor pullback and the exterior base-change
isomorphism. Relative determinant and invariant-measure comparisons are separate. -/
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
local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
local notation "M₀" => identityDifferential (A := A) B
local notation "d" => n * (n - 1) / 2

/-- Pull back the same relative exterior power along the identity section. -/
def integralInvariantTopIdentity (formValue : ⋀[B]^d Ω[B⁄A]) : ⋀[A]^d M₀ := by
  letI := (counit (A := A) B).toAlgebra
  exact (TauCeti.exteriorPower.equivBaseChange (R := B) (M := Ω[B⁄A]) A d).symm
    ((1 : A) ⊗ₜ[B] formValue)

/-- This canonical exterior pullback is the wedge of the same degree-one pullbacks. -/
theorem integralInvariantTopIdentity_wedge (v : Fin d → Ω[B⁄A]) :
    L.integralInvariantTopIdentity D m (exteriorPower.ιMulti B d v) =
      exteriorPower.ιMulti A d (fun i => L.integralIdentityPullback D m (v i)) := by
  letI := (counit (A := A) B).toAlgebra
  change (TauCeti.exteriorPower.equivBaseChange (R := B) (M := Ω[B⁄A]) A d).symm
      ((1 : A) ⊗ₜ[B] exteriorPower.ιMulti B d v) =
    exteriorPower.ιMulti A d (fun i => (1 : A) ⊗ₜ[B] v i)
  simpa using TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti
    (R := B) (M := Ω[B⁄A]) A (1 : A) v

private theorem integralInvariantTopIdentity_smul (b : B) (formValue : ⋀[B]^d Ω[B⁄A]) :
    L.integralInvariantTopIdentity D m (b • formValue) =
      counit (A := A) B b • L.integralInvariantTopIdentity D m formValue := by
  letI := (counit (A := A) B).toAlgebra
  change (TauCeti.exteriorPower.equivBaseChange (R := B) (M := Ω[B⁄A]) A d).symm
      ((1 : A) ⊗ₜ[B] (b • formValue)) =
    counit (A := A) B b •
      (TauCeti.exteriorPower.equivBaseChange (R := B) (M := Ω[B⁄A]) A d).symm
        ((1 : A) ⊗ₜ[B] formValue)
  have hbal : (1 : A) ⊗ₜ[B] (b • formValue) =
      counit (A := A) B b • ((1 : A) ⊗ₜ[B] formValue) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    rfl
  rw [hbal, map_smul]

/-- The ordered invariant top generator specializes to its identity wedge. -/
theorem integralInvariantTopIdentity_form
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.integralInvariantTopIdentity D m (L.integralInvariantTopForm D m hm) =
      (L.geometricDilatationSource_integralIdentityBasis D m hm).exteriorPower d
        ⟨Finset.univ, by simp⟩ := by
  classical
  let s : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp⟩
  change L.integralInvariantTopIdentity D m
      ((L.integralInvariantBasis D m hm).exteriorPower d s) =
    (L.geometricDilatationSource_integralIdentityBasis D m hm).exteriorPower d s
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [L.integralInvariantTopIdentity_wedge D m]
  congr 1
  funext i
  exact L.integralInvariantIdentity_basis D m hm _

/-- Every top form specializes with its same coordinate evaluated by the counit. -/
theorem integralInvariantTopIdentity_expansion
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (formValue : ⋀[B]^d Ω[B⁄A]) :
    L.integralInvariantTopIdentity D m formValue =
      counit (A := A) B (L.integralInvariantTopCoordinate D m hm formValue) •
        ((L.geometricDilatationSource_integralIdentityBasis D m hm).exteriorPower d
          ⟨Finset.univ, by simp⟩) := by
  conv_lhs => rw [← L.integralInvariantTopForm_expansion D m hm formValue]
  rw [L.integralInvariantTopIdentity_smul D m,
    L.integralInvariantTopIdentity_form D m hm]

end LocalDensityMass.BasedLattice
