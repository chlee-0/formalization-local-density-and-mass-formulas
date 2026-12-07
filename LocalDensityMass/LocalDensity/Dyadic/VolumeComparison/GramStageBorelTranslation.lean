import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramBorelComparison
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramStageTranslation
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeAction

/-! Left translation commutes with the Borel comparison on all Cho
points in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

universe u

local instance gramStageBorelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramStageBorelCharZero : CharZero K := charZero K
local instance gramStageBorelNormed : NontriviallyNormedField K := normedFieldStructure K
local instance gramStageBorelUltra : IsUltrametricDist K := ultrametric K
local instance gramStageBorelProper : ProperSpace K := proper K
local instance gramStageBorelDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramStageBorelResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramStageBorelResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramStageBorelAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local notation "G" => RelativeGramIsometryPoints K L

local instance gramStageBorelMeasurable : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

/-- The Cho stage translation corresponds to the integral Gram translation. -/
theorem gramStageLeft_commutes
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)
    (g : X) (y : G) :
    let e : G ≃ᵐ X := gramMeasurableEquiv K L m hm
    let p := relativeGramNaivePointEquiv L (e.symm g)
    L.densityStageLeftEquiv D m hm A g (e y) = e (gramGramLeftEquiv K L p y) := by
  dsimp only
  let e : G ≃ᵐ X := gramMeasurableEquiv K L m hm
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply Subtype.ext
  rw [gramGramLeftEquiv_val]
  have h := choRelativeGramPointEquiv_left L D m hm g (e y)
  change (e.symm (L.densityStageLeftEquiv D m hm A g (e y))).val =
    (e.symm g).val * (e.symm (e y)).val at h
  rw [e.symm_apply_apply] at h
  exact h

end LocalDensityMass.Manuscript.Section08
