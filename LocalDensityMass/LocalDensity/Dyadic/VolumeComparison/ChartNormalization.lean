import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.ChartJet
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice

/-! The shear fixes the zero slice and has determinant one. -/

noncomputable section

open Set Metric
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension

private theorem tangentShear_det_symm {F : Type*} [NontriviallyNormedField F]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (σ : (J → F) →L[F] (I → F)) :
    LinearMap.det (choTangentShear σ).symm.toLinearEquiv.toLinearMap = 1 := by
  let b := (Pi.basisFun F I).prod (Pi.basisFun F J)
  let f := (choTangentShear σ).symm.toLinearEquiv.toLinearMap
  let B : Matrix I J F := fun i j => -σ (Pi.single j 1) i
  have hm : LinearMap.toMatrix b b f = Matrix.fromBlocks 1 B 0 1 := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    all_goals
      rename_i i j
      first
      | change _ = (1 : Matrix I I F) i j
      | change _ = B i j
      | change _ = (0 : F)
      | change _ = (1 : Matrix J J F) i j
      simp [LinearMap.toMatrix_apply, b, f, B, Module.Basis.prod_apply,
        Pi.basisFun_apply, Pi.basisFun_repr, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    Matrix.det_one, mul_one]

local instance actualNormalizationPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance actualNormalizationNormed : NontriviallyNormedField K := normedFieldStructure K
local instance actualNormalizationComplete : CompleteSpace K := complete_field K
local instance actualNormalizationCharZero : CharZero K := charZero K
local instance actualNormalizationUltra : IsUltrametricDist K := ultrametric K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
local notation "G" => RelativeGramIsometryPoints K L
local notation "I" => Fin (orthogonalDimension n)
local notation "J" => BasedLattice.GramUpperIndex n
local notation "W" => (I → K)
local notation "U" => (J → K)

/-- The tangent fibre of the derivative ball is unchanged. -/
theorem chartDerivative_slice (g : G) (r : ℝ) :
    relativeGramTangentSlice (chartDerivative K L g) r =
      relativeGramTangentSlice (choRelativeCoverDerivative K L g) r := by
  ext w
  let D := choRelativeCoverDerivative K L g
  let e := choTangentShear (chartShear K L g)
  have he : e (w, 0) = (w, 0) := by simp [e]
  change (w, (0 : U)) ∈ (D.trans e) '' closedBall 0 r ↔ (w, (0 : U)) ∈ D '' closedBall 0 r
  constructor
  · rintro ⟨x, hx, heq⟩
    exact ⟨x, hx, e.injective (heq.trans he.symm)⟩
  · rintro ⟨x, hx, heq⟩
    exact ⟨x, hx, (congrArg e heq).trans he⟩

/-- The inverse derivatives have the same signed determinant, in the same basis order. -/
theorem chartDerivative_coefficient (g : G) :
    relativeGramMixedCoefficient (chartDerivative K L g) =
      relativeGramMixedCoefficient (choRelativeCoverDerivative K L g) := by
  classical
  let D := choRelativeCoverDerivative K L g
  let e := choTangentShear (chartShear K L g)
  let b := (Matrix.stdBasis K (Fin n) (Fin n)).reindex (relativeGramEntryOrder n).symm
  let v : I ⊕ J → W × U :=
    Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1))
  apply Units.ext
  rw [relativeGramMixedCoefficient_eq, relativeGramMixedCoefficient_eq]
  let Dlin := D.toLinearEquiv
  let f := e.symm.toLinearEquiv.toLinearMap
  change b.det (Dlin.symm ∘ f ∘ v) = b.det (Dlin.symm ∘ v)
  calc
    b.det (Dlin.symm ∘ f ∘ v) = (b.map Dlin).det (f ∘ v) :=
      (b.det_map Dlin (f ∘ v)).symm
    _ = LinearMap.det f * (b.map Dlin).det v := (b.map Dlin).det_comp f v
    _ = (b.map Dlin).det v := by
      have hf : LinearMap.det f = 1 := tangentShear_det_symm (chartShear K L g)
      rw [hf, one_mul]
    _ = b.det (Dlin.symm ∘ v) := b.det_map Dlin v

end LocalDensityMass.Manuscript.Section08
