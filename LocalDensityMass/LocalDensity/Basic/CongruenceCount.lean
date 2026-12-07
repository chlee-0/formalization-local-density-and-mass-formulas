import LocalDensityMass.Lattice.LocalLattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Gram congruence counts and their half-normalized limit over a commutative ring.
Only the invertibility theorem requires a discrete valuation ring. -/

noncomputable section

open Filter Topology

namespace LocalDensity

variable {A : Type*} [CommRing A] {n : ℕ}

/-- All matrices satisfying the Gram equation modulo `π ^ k`. -/
def CongruenceSolutions (π : A) (B : Matrix (Fin n) (Fin n) A) (k : ℕ) :=
  {X : Matrix (Fin n) (Fin n) (LocalDensityMass.CongruenceRing π k) //
    X.transpose * (B.map (Ideal.Quotient.mk _)) * X = B.map (Ideal.Quotient.mk _)}

/-- A finite residue ring makes the solution type finite at every level. -/
theorem congruenceSolutions_finite (π : A) (B : Matrix (Fin n) (Fin n) A)
    {κ : Type*} [CommRing κ] [Finite κ] (ρ : A →+* κ)
    (hρ : Function.Surjective ρ) (hker : RingHom.ker ρ = Ideal.span {π}) (k : ℕ) :
    Finite (CongruenceSolutions π B k) := by
  letI := LocalDensityMass.finite_principal_pow_quotient π ρ hρ hker k
  unfold CongruenceSolutions
  infer_instance

/-- The cardinality of the all-matrix solution type. -/
def congruenceCount (π : A) (B : Matrix (Fin n) (Fin n) A) (k : ℕ) : ℕ :=
  Nat.card (CongruenceSolutions π B k)

def unhalvedDensitySequence (π : A) (B : Matrix (Fin n) (Fin n) A)
    (κ : Type*) [Fintype κ] (k : ℕ) : ℝ :=
  (Fintype.card κ : ℝ) ^ (-((k * (n * (n - 1) / 2) : ℕ) : ℤ)) *
    (congruenceCount π B k : ℝ)

/-- The Gram count with the factor `1/2` and signed exponent `-k * (n * (n - 1) / 2)`. -/
def densitySequence (π : A) (B : Matrix (Fin n) (Fin n) A)
    (κ : Type*) [Fintype κ] (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * unhalvedDensitySequence π B κ k

/-- The half-normalized Gram counts converge to the indicated density. -/
def HasLocalDensity (π : A) (B : Matrix (Fin n) (Fin n) A)
    (κ : Type*) [Fintype κ] (β : ℝ) : Prop :=
  Tendsto (densitySequence π B κ) atTop (𝓝 β)

theorem HasLocalDensity.unique {π : A} {B : Matrix (Fin n) (Fin n) A}
    {κ : Type*} [Fintype κ] {a b : ℝ}
    (ha : HasLocalDensity π B κ a) (hb : HasLocalDensity π B κ b) : a = b :=
  tendsto_nhds_unique ha hb

/-- Beyond the valuation of the Gram determinant, every solution is a unit. -/
theorem congruenceSolution_isUnit [IsDomain A] [IsDiscreteValuationRing A]
    (π : A) (B : Matrix (Fin n) (Fin n) A) (hπ : Irreducible π) (k : ℕ)
    (hk : IsDiscreteValuationRing.addVal A B.det < (k : ℕ∞))
    (X : CongruenceSolutions π B k) : IsUnit X.val := by
  let R := LocalDensityMass.CongruenceRing π k
  let q : A →+* R := Ideal.Quotient.mk (Ideal.span {π ^ k})
  have hdet : q B.det ≠ 0 := by
    intro hz
    have hd : π ^ k ∣ B.det :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hv := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    rw [hπ.addVal_pow k] at hv
    exact (not_le_of_gt hk) hv
  letI : Nontrivial R := nontrivial_of_ne (q B.det) 0 hdet
  letI : IsLocalRing R := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hgram : X.val.det * q B.det * X.val.det = q B.det := by
    have h := congrArg Matrix.det X.property
    simp only [Matrix.det_mul, Matrix.det_transpose] at h
    change X.val.det * (q.mapMatrix B).det * X.val.det = (q.mapMatrix B).det at h
    rwa [← q.map_det B] at h
  have hsq : q B.det * X.val.det ^ 2 = q B.det := by
    calc
      q B.det * X.val.det ^ 2 = X.val.det * q B.det * X.val.det := by ring
      _ = q B.det := hgram
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (X.val.det ^ 2) with hu | hu
  · exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hu
  · have hz : (1 - X.val.det ^ 2) * q B.det = 0 := by
      calc
        (1 - X.val.det ^ 2) * q B.det = q B.det - q B.det * X.val.det ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq.symm
    exact (hdet (hu.mul_left_cancel (by simpa using hz))).elim

end LocalDensity
