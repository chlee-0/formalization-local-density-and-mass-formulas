import LocalDensityMass.Lattice.LocalLattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
The density is a limit of Gram-congruence counts. Convergence
is a visible proposition, not an axiom or a definition by the formula RHS.
-/

noncomputable section
namespace LocalDensityMass

open Filter Topology

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) {n : ℕ} (L : BasedLattice A F n)

def orthogonalDimension (n : ℕ) : ℕ := n * (n - 1) / 2

/-- All matrices satisfying the source bilinear Gram congruence. Invertibility
is not imposed: the manuscript deduces it only at sufficiently deep levels. -/
def CongruenceSolutions (r : ℕ) :=
  {X : Matrix (Fin n) (Fin n) (CongruenceRing D.uniformizer r) //
    X.transpose * (L.gram.map (Ideal.Quotient.mk _)) * X =
      L.gram.map (Ideal.Quotient.mk _)}

instance congruenceSolutions_finite (r : ℕ) : Finite (CongruenceSolutions D L r) := by
  letI := D.quotient_finite r
  unfold CongruenceSolutions
  infer_instance

def congruenceCount (r : ℕ) : ℕ := Nat.card (CongruenceSolutions D L r)

def unhalvedDensitySequence (r : ℕ) : ℝ :=
  (Fintype.card κ : ℝ) ^ (-((r * orthogonalDimension n : ℕ) : ℤ)) *
    (congruenceCount D L r : ℝ)

/-- Includes the paper's factor `1/2` and signed exponent `-rd`. -/
def densitySequence (r : ℕ) : ℝ := (1 / 2 : ℝ) * unhalvedDensitySequence D L r

/-- The semantic assertion that `β_L` is the paper's local density.
Putting the constant factor inside the limit is equivalent once convergence
of the unhalved sequence is proved. No convergence is asserted here. -/
def HasLocalDensity (β_L : ℝ) : Prop :=
  Tendsto (densitySequence D L) atTop (𝓝 β_L)

theorem hasLocalDensity_of_unhalved {v : ℝ}
    (h : Tendsto (unhalvedDensitySequence D L) atTop (𝓝 v)) :
    HasLocalDensity D L (v / 2) := by
  have hm : Tendsto (fun r => (1 / 2 : ℝ) * unhalvedDensitySequence D L r)
      atTop (𝓝 ((1 / 2 : ℝ) * v)) := tendsto_const_nhds.mul h
  change Tendsto (fun r => (1 / 2 : ℝ) * unhalvedDensitySequence D L r)
    atTop (𝓝 (v / 2))
  simpa [div_eq_mul_inv, mul_comm] using hm

theorem unhalved_of_hasLocalDensity {v : ℝ} (h : HasLocalDensity D L v) :
    Tendsto (unhalvedDensitySequence D L) atTop (𝓝 (2 * v)) := by
  have hm : Tendsto (fun r => (2 : ℝ) * densitySequence D L r)
      atTop (𝓝 (2 * v)) := tendsto_const_nhds.mul h
  simpa [densitySequence, ← mul_assoc] using hm

theorem HasLocalDensity.unique {a b : ℝ}
    (ha : HasLocalDensity D L a) (hb : HasLocalDensity D L b) : a = b :=
  tendsto_nhds_unique ha hb

/-- A local density together with the limit of its normalized congruence counts. -/
structure DensityWitness where
  value : ℝ
  has_limit : HasLocalDensity D L value

/-- Source `eq:kitaoka-density-definition`, stated using an integral lift.
For `r ≥ e`, independence of the lift is still an N02 proof obligation. -/
def IsKitaokaLift (r : ℕ) (Y : Matrix (Fin n) (Fin n) A) : Prop :=
  let C := Y.transpose * L.gram * Y - L.gram
  (∀ a b, D.uniformizer ^ r ∣ C a b) ∧
    ∀ a, (2 * D.uniformizer ^ r) ∣ C a a

def KitaokaSolutions (r : ℕ) :=
  {X : Matrix (Fin n) (Fin n) (CongruenceRing D.uniformizer r) //
    ∃ Y : Matrix (Fin n) (Fin n) A,
      Y.map (Ideal.Quotient.mk _) = X ∧ IsKitaokaLift D L r Y}

instance kitaokaSolutions_finite (r : ℕ) : Finite (KitaokaSolutions D L r) := by
  letI := D.quotient_finite r
  unfold KitaokaSolutions
  infer_instance

def kitaokaSequence (r : ℕ) : ℝ :=
  (Fintype.card κ : ℝ) ^ (-((r * orthogonalDimension n : ℕ) : ℤ)) *
    (Nat.card (KitaokaSolutions D L r) : ℝ)

def HasKitaokaDensity (β_K : ℝ) : Prop :=
  Tendsto (kitaokaSequence D L) atTop (𝓝 β_K)

end LocalDensityMass
