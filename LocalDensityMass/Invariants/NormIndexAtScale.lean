import LocalDensityMass.Invariants.NormIndexFormula
import LocalDensityMass.Foundations.LatticeTheory.ModularIteration
import LocalDensityMass.Invariants.NormIndexGap

/-! Norm indices on the initial prefix and at occurring scales. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The source lambda formula as an integer equality at the scale.
The scale ideal supplies the bound before natural subtraction is cast. -/
theorem normCongruenceIndex_at_scale_int
    (j : (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).index) :
    let s := (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).scale j
    ((L.normCongruenceIndex D s).toNat : ℤ) =
      (D.ramificationIndex : ℤ) + (s : ℤ) -
        (((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s +
          L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s) / 2 : ℕ) : ℤ) := by
  let s := (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).scale j
  have hs : L.scaleIdeal (L.pairingLattice D.uniformizer s) =
      Ideal.span {D.uniformizer ^ s} :=
    L.occurring_scaleIdeal_finiteModular D.uniformizer D.uniformizer_irreducible j
  have hi := L.two_scaleIdeal_le_weightIdeal (L.pairingLattice D.uniformizer s) D.uniformizer
  rw [hs,Ideal.span_singleton_mul_span_singleton,D.two_eq,mul_assoc,← pow_add,
    Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit,
    L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible s] at hi
  have hw := (DVR.span_pow_le_span_pow_iff D.uniformizer D.uniformizer_irreducible
    (D.ramificationIndex+s)
    (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)).mp hi
  have hnw := L.canonicalNormExponent_le_weightExponent
    D.uniformizer D.uniformizer_irreducible s
  have hfloor : (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s +
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s) / 2 ≤
        D.ramificationIndex+s := by omega
  have hl := L.normCongruenceIndex_of_scaleIdeal_eq D s hs
  change ((L.normCongruenceIndex D s).toNat : ℤ) = _
  rw [hl,Nat.cast_sub hfloor,Nat.cast_add]

/-- Lambda is nondecreasing before the first occurring scale.
The index bound is exactly j<=s_1. No numeric monotonicity certificate is assumed. -/
theorem normCongruenceIndex_initial_mono {i j : ℕ} (hij : i≤j)
    (hj : ∀ s∈L.jordanScales D,j≤s) :
    (L.normCongruenceIndex D i).toNat ≤ (L.normCongruenceIndex D j).toNat := by
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  have hAj : L.pairingLattice D.uniformizer j=⊤ := by
    apply top_unique
    intro x _
    rw [← J.decomposition.assembly.apply_symm_apply x,
      J.decomposition.pairingLattice_coordinates]
    intro p
    rw [((J.modular p).presentation D.uniformizer_irreducible.ne_zero).pairingLattice_eq_top
      (hj (J.scale p) (L.scale_mem_jordanScales D p))]
    trivial
  let u : (L.pairingLattice D.uniformizer j) →ₗ[A] L.pairingLattice D.uniformizer i :=
    Submodule.inclusion (L.pairingLattice_antitone D.uniformizer hij)
  let f : L.NormCongruenceQuotient D j →ₗ[A] L.NormCongruenceQuotient D i :=
    (L.normLatticeIn D j).liftQ ((L.normLatticeIn D i).mkQ.comp u) (by
      intro x hx
      apply (Submodule.Quotient.mk_eq_zero (L.normLatticeIn D i)).mpr
      apply (L.mem_normLatticeIn D i (u x)).mpr
      exact (mul_dvd_mul_left 2 (pow_dvd_pow D.uniformizer hij)).trans
        ((L.mem_normLatticeIn D j x).mp hx))
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := (L.normLatticeIn D i).mkQ_surjective z
    have hxj : x.val∈L.pairingLattice D.uniformizer j := by rw [hAj];trivial
    refine ⟨Submodule.Quotient.mk (⟨x.val,hxj⟩ : L.pairingLattice D.uniformizer j), ?_⟩
    rfl
  have hlen := Module.length_le_of_surjective f hf
  change L.normCongruenceIndex D i ≤ L.normCongruenceIndex D j at hlen
  rw [← ENat.coe_toNat (L.normCongruenceIndex_ne_top D i),
    ← ENat.coe_toNat (L.normCongruenceIndex_ne_top D j)] at hlen
  exact_mod_cast hlen
end LocalDensityMass.BasedLattice
