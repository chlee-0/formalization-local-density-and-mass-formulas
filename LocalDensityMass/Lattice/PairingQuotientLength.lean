import LocalDensityMass.Foundations.CommutativeAlgebra.NormStepLengths
import LocalDensityMass.Invariants.NormCongruenceIndex

noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

-- Explicit parameters avoid the rejected A7f projection-notation precheck.
private abbrev PairingCoordinates (i : ℕ) :=
  (j : (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).index) →
    Fin ((L.jordanAssembly D.uniformizer D.uniformizer_irreducible).rank j) →
      A ⧸ Ideal.span ({D.uniformizer ^
        (i-(L.jordanAssembly D.uniformizer D.uniformizer_irreducible).scale j)} : Set A)

private def pairingCoordinateReduction (i : ℕ) :
    (Fin n → A) →ₗ[A] L.PairingCoordinates D i :=
  { toFun := fun x j k => Ideal.Quotient.mk _
      ((L.jordanAssembly D.uniformizer D.uniformizer_irreducible).decomposition.assembly.symm x j k)
    map_add' := by intros;ext j k;simp
    map_smul' := by
      intro a x
      ext j k
      let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
      change Ideal.Quotient.mk _ (J.decomposition.assembly.symm (a • x) j k) =
        a • Ideal.Quotient.mk _ (J.decomposition.assembly.symm x j k)
      rw [map_smul J.decomposition.assembly.symm]
      exact map_smul (Ideal.Quotient.mkₐ A _).toLinearMap a _ }

private theorem pairingCoordinateReduction_surjective (i : ℕ) :
    Function.Surjective (L.pairingCoordinateReduction D i) := by
  intro x
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  choose y hy using fun j k => Ideal.Quotient.mk_surjective (x j k)
  refine ⟨J.decomposition.assembly y, ?_⟩
  ext j k
  change Ideal.Quotient.mk _ ((J.decomposition.assembly.symm
    (J.decomposition.assembly y)) j k) = x j k
  rw [J.decomposition.assembly.symm_apply_apply]
  exact hy j k

private theorem pairingCoordinateReduction_kernel (i : ℕ) :
    LinearMap.ker (L.pairingCoordinateReduction D i) =
      L.pairingLattice D.uniformizer i := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  ext x
  change L.pairingCoordinateReduction D i x = 0 ↔ x ∈ L.pairingLattice D.uniformizer i
  have hc : x ∈ L.pairingLattice D.uniformizer i ↔
      ∀ j, J.decomposition.assembly.symm x j ∈
        (J.decomposition.block j).pairingLattice D.uniformizer i := by
    conv_lhs => rw [← J.decomposition.assembly.apply_symm_apply x]
    exact J.decomposition.pairingLattice_coordinates _ _ _
  rw [hc]
  constructor
  · intro hx j
    apply ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).pairingLattice_mem
      D.uniformizer_irreducible.ne_zero i _ |>.mpr
    have hdiv : ∀ k, D.uniformizer ^ (i-J.scale j) ∣ J.decomposition.assembly.symm x j k := by
      intro k
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      exact congrFun (congrFun hx j) k
    choose y hy using hdiv
    exact ⟨y,funext hy⟩
  · intro hx
    ext j k
    obtain ⟨y,hy⟩ := ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).pairingLattice_mem
      D.uniformizer_irreducible.ne_zero i _ |>.mp (hx j)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨y k,congrFun hy k⟩

/-- L/A_i length from its canonical modular coordinates.
This includes absent scales and i=0. No rank/basis/count certificate is a caller premise. -/
private theorem pairingQuotient_length (i : ℕ) :
    Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer i) =
      ((∑ j : (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).index,
        (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).rank j *
          (i-(L.jordanAssembly D.uniformizer D.uniformizer_irreducible).scale j)) : ℕ∞) := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  let f := L.pairingCoordinateReduction D i
  have he := (f.quotKerEquivOfSurjective
    (L.pairingCoordinateReduction_surjective D i)).length_eq
  rw [L.pairingCoordinateReduction_kernel D i] at he
  rw [he,Module.length_pi_of_fintype]
  have hpow (r : ℕ) : Module.length A (A ⧸ Ideal.span ({D.uniformizer ^ r} : Set A)) = (r : ℕ∞) := by
    rw [show Ideal.span ({D.uniformizer ^ r} : Set A) = IsLocalRing.maximalIdeal A ^ r by
      rw [D.uniformizer_irreducible.maximalIdeal_eq,Ideal.span_singleton_pow],
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  simp_rw [Module.length_pi_of_fintype,hpow]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sum,Nat.cast_mul,ENat.natCast_sub]

/-- The intrinsic source sum,using the same internally grouped blocks. -/
theorem pairingQuotient_length_intrinsic (i : ℕ) :
    Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer i) =
      ((∑ s∈L.jordanScales D,L.jordanRank D s * (i-s)) : ℕ∞) := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.pairingQuotient_length D i]
  rw [L.jordanScales_eq D J.toFiniteModularAssembly]
  change (∑ j:J.index,(J.rank j : ℕ∞) * ((i : ℕ∞)-J.scale j)) =
    ∑ s∈Finset.univ.image J.scale,(L.jordanRank D s : ℕ∞) * ((i : ℕ∞)-s)
  rw [Finset.sum_image (fun a _ b _ h => J.scale_injective h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.jordanRank_eq_block D J j]
end LocalDensityMass.BasedLattice
