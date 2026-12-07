import LocalDensityMass.Invariants.NormIndexGap
import Mathlib.Algebra.BigOperators.Intervals

/-! The initial-segment step in the proof of `thm:volume-exponent`. Before
the first occurring Jordan scale, A_i = L and the norm index is nondecreasing. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem jordanScales_nonempty : (L.jordanScales D).Nonempty := by
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  obtain ⟨j⟩ := J.decomposition.index_nonempty
  exact ⟨J.scale j, L.scale_mem_jordanScales D j⟩

/-- The source first scale is computed from the intrinsic nonempty scale set. -/
def leastJordanScale : ℕ :=
  (L.jordanScales D).min' (L.jordanScales_nonempty D)

private theorem leastJordanScale_le (j :
    (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).index) :
    L.leastJordanScale D ≤
      (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).scale j :=
  (L.jordanScales D).min'_le _ (L.scale_mem_jordanScales D j)

/-- Every block remains unscaled throughout the source initial segment. -/
theorem pairingLattice_eq_top_of_le_leastJordanScale (i : ℕ)
    (hi : i ≤ L.leastJordanScale D) : L.pairingLattice D.uniformizer i = ⊤ := by
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.pairingLattice_finiteModular D.uniformizer D.uniformizer_irreducible i]
  change (⨆ j : J.index,
    L.scalarLattice (J.decomposition.blockRange j) (D.uniformizer^(i-J.scale j))) = ⊤
  have hz (j : J.index) : i - J.scale j = 0 :=
    Nat.sub_eq_zero_of_le (hi.trans (L.leastJordanScale_le D j))
  simp_rw [hz, pow_zero, scalarLattice, one_smul, Submodule.map_id]
  exact J.decomposition.iSup_blockRange

private theorem initial_exponents (i : ℕ) (hi : i ≤ L.leastJordanScale D) :
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i =
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 ∧
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i =
        L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 := by
  have htop := L.pairingLattice_eq_top_of_le_leastJordanScale D i hi
  have hzero := L.pairingLattice_eq_top_of_le_leastJordanScale D 0 (Nat.zero_le _)
  constructor
  · simp only [canonicalNormExponent, htop, hzero]
  · simp only [canonicalWeightExponent, htop, hzero]

/-- The length formula is monotone while its two ideals stay fixed. -/
theorem normCongruenceIndex_monotone_initial :
    MonotoneOn (fun i => (L.normCongruenceIndex D i).toNat)
      (Set.Icc 0 (L.leastJordanScale D)) := by
  intro i hi j hj hij
  obtain ⟨hνi,hωi⟩ := L.initial_exponents D i hi.2
  obtain ⟨hνj,hωj⟩ := L.initial_exponents D j hj.2
  change (L.normCongruenceIndex D i).toNat ≤ (L.normCongruenceIndex D j).toNat
  rw [L.normCongruenceIndex_eq_formula D i, L.normCongruenceIndex_eq_formula D j,
    hνi, hωi, hνj, hωj]
  omega

/-- Initial value plus all positive increments equals the value at the first scale,
including first scale zero and constant stretches. -/
theorem normCongruenceIndex_initial_positive_variation :
    (L.normCongruenceIndex D 0).toNat +
      (∑ i ∈ Finset.Ico 0 (L.leastJordanScale D),
        ((L.normCongruenceIndex D (i+1)).toNat -
          (L.normCongruenceIndex D i).toNat)) =
      (L.normCongruenceIndex D (L.leastJordanScale D)).toNat := by
  let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
  have htel : ∀ t, t ≤ L.leastJordanScale D →
      a 0 + (∑ i ∈ Finset.Ico 0 t, (a (i+1) - a i)) = a t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_Ico_succ_top (Nat.zero_le t), ← Nat.add_assoc, ih (by omega)]
      have hm : a t ≤ a (t+1) := L.normCongruenceIndex_monotone_initial D
        ⟨Nat.zero_le t, by omega⟩ ⟨Nat.zero_le _, ht⟩ (Nat.le_succ t)
      omega
  exact htel _ le_rfl

end LocalDensityMass.BasedLattice
