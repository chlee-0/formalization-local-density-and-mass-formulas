import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBasis
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPhysicalComparison
import QuadFormsKB.Tamagawa.Measure.Weil.AdditiveChart

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace LocalDensity.GramMapDifferential VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalNormalJetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalNormalJetCharZero : CharZero K := charZero K
local instance finalNormalJetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalNormalJetUltra : IsUltrametricDist K := ultrametric K
local instance finalNormalJetProper : ProperSpace K := proper K
local instance finalNormalJetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalNormalJetFintype : Fintype (Residue K) := residueFintype K
local instance finalNormalJetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalNormalJetCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalNormalJetComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "T" => gramStableTangent K L
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "Idx" => Fin d ⊕ Upper
local notation "Sym" => symmetricLattice K n
local notation "gPoint" => NaiveOrthogonal.Point L.gram K

-- The normal coordinate is the differential of the literal Gram error.
theorem choFinal_normalJet
    (g : gPoint) (B : M ≃L[K] W × U) (f : M → W × U) (r : ℝ)
    (hr : 0 < r) (hDer : HasStrictFDerivAt f B.toContinuousLinearMap g.matrix)
    (hNormal : ∀ Y ∈ closedBall g.matrix r,
      (f Y).2 = fun p : Upper =>
        (Y.transpose * J L.gram * Y - J L.gram) p.val.1 p.val.2) :
    ∀ Y, (B Y).2 = choFinal_upperEntries K n (L.gramFibreDerivative g Y) := by
  let up : M →L[K] U := ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj («R» := K) (φ := fun _ : Fin n => K) p.val.2).comp
      (ContinuousLinearMap.proj («R» := K) (φ := fun _ : Fin n => Fin n → K) p.val.1)
  have h := up.hasStrictFDerivAt.comp g.matrix
    (hasStrictFDerivAt_gramError (J L.gram) g.matrix)
  have hAgree : (fun Y => (f Y).2) =ᶠ[𝓝 g.matrix]
      (fun Y => up (Y.transpose * J L.gram * Y - J L.gram)) := by
    filter_upwards [closedBall_mem_nhds g.matrix hr] with Y hY
    exact hNormal Y hY
  have heq := (h.hasFDerivAt.congr_of_eventuallyEq hAgree).fderiv.symm.trans
    hDer.snd.hasFDerivAt.fderiv
  intro Y
  have hY := DFunLike.congr_fun heq Y
  change up (gramDerivative (J L.gram) g.matrix Y) = (B Y).2 at hY
  rw [← hY]
  funext p
  change (Y.transpose * J L.gram * g.matrix + g.matrix.transpose * J L.gram * Y)
      p.val.1 p.val.2 =
    (g.matrix.transpose * J L.gram * Y + (g.matrix.transpose * J L.gram * Y).transpose)
      p.val.1 p.val.2
  have hS : (J L.gram).IsSymm := congrArg J L.gram_symmetric.eq
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc, add_comm]


end LocalDensityMass.Manuscript.Section08
