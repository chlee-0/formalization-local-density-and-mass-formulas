import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeVolumeComparison
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPointComparison

/-! Left multiplication on the Gram tubes of `eq:bilinear-density-definition`
used for the comparison in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension
open scoped Matrix.Norms.Elementwise

universe u

local instance gramTubeActionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramTubeActionCharZero : CharZero K := charZero K
local instance gramTubeActionNormed : NontriviallyNormedField K := normedFieldStructure K
local instance gramTubeActionUltra : IsUltrametricDist K := ultrametric K
local instance gramTubeActionProper : ProperSpace K := proper K
local instance gramTubeActionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramTubeActionResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramTubeActionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "P" => NaiveOrthogonal.Point L.gram A
local notation "G" => RelativeGramIsometryPoints K L

/-- Left multiplication on the Gram fibre, using its matrix point
equivalence. -/
def gramGramLeftEquiv (p : P) : G ≃ G :=
  let e := relativeGramNaivePointEquiv L
  (e.trans (Equiv.mulLeft p)).trans e.symm

theorem gramGramLeftEquiv_val (p : P) (g : G) :
    (gramGramLeftEquiv K L p g).val = p.matrix * g.val := rfl

theorem continuous_gramGramLeftEquiv (p : P) :
    Continuous (gramGramLeftEquiv K L p : G → G) := by
  change Continuous (fun g : G => (⟨p.matrix * g.val, _⟩ : G))
  exact (continuous_const.matrix_mul continuous_subtype_val).subtype_mk _

private theorem gramTube_gram_mul (p : P) (Y : MA) :
    (p.matrix * Y).transpose * L.gram * (p.matrix * Y) = Y.transpose * L.gram * Y := by
  have hp : p.matrix.transpose * L.gram * p.matrix = L.gram := by
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using p.gram_eq
  calc
    _ = Y.transpose * (p.matrix.transpose * L.gram * p.matrix) * Y := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = _ := by rw [hp]

/-- An integral isometry moves the entire tube by left multiplication. -/
def gramTubeLeftEquiv (r : ℕ) (p : P) :
    RelativeGramTubePoints K L r ≃ RelativeGramTubePoints K L r where
  toFun X := ⟨p.matrix * X.val, by
    intro i j
    rw [gramTube_gram_mul K L p X.val]
    exact X.property i j⟩
  invFun X := ⟨p.inverse * X.val, by
    have h := gramTube_gram_mul K L p⁻¹ X.val
    change (p.inverse * X.val).transpose * L.gram * (p.inverse * X.val) =
      X.val.transpose * L.gram * X.val at h
    intro i j
    rw [h]
    exact X.property i j⟩
  left_inv X := by
    apply Subtype.ext
    change p.inverse * (p.matrix * X.val) = X.val
    rw [← mul_assoc, p.inverse_mul, one_mul]
  right_inv X := by
    apply Subtype.ext
    change p.matrix * (p.inverse * X.val) = X.val
    rw [← mul_assoc, p.mul_inverse, one_mul]

/-- The correction depends only on the Gram error. Its placement on
the right makes the isometry projection equivariant for left translation. -/
theorem dyadicGramRelativeTubeProduct_fst_left
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (p : P) (X : RelativeGramTubePoints K L r) :
    (dyadicGramRelativeTubeProduct K L r hr (gramTubeLeftEquiv K L r p X)).1.val =
      p.matrix * (dyadicGramRelativeTubeProduct K L r hr X).1.val := by
  have hError : GramTubeSupport.errorInTube K L (gramTubeLeftEquiv K L r p X) =
      GramTubeSupport.errorInTube K L X := by
    apply Subtype.ext
    funext q
    change ((p.matrix * X.val).transpose * L.gram * (p.matrix * X.val) - L.gram) q.val.1 q.val.2 =
      (X.val.transpose * L.gram * X.val - L.gram) q.val.1 q.val.2
    rw [gramTube_gram_mul K L p X.val]
  change (p.matrix * X.val) * _ = p.matrix * (X.val * _)
  rw [hError, mul_assoc]

/-- Projection from the tube commutes with left multiplication on the
Gram fibre. -/
theorem dyadicGramRelativeTubeProjection_left
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (p : P) (X : RelativeGramTubePoints K L r) :
    (dyadicGramRelativeTubeProduct K L r hr (gramTubeLeftEquiv K L r p X)).1 =
      gramGramLeftEquiv K L p (dyadicGramRelativeTubeProduct K L r hr X).1 := by
  apply Subtype.ext
  rw [gramGramLeftEquiv_val]
  exact dyadicGramRelativeTubeProduct_fst_left K L r hr p X

end LocalDensityMass.Manuscript.Section08
