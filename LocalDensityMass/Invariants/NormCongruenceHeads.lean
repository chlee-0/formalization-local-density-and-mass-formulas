import LocalDensityMass.Invariants.NormCongruenceIndex
import LocalDensityMass.Lattice.NormLatticeAdaptedBasisExists

/-! The two head generators of the norm-congruence quotient
in the μ_i=2 argument of Proposition 7.3. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Only the first two adapted basis classes are needed in the quotient A_i/B_i. The index type automatically allows rank one. -/
theorem normCongruenceQuotient_exists_spanning_heads (i : ℕ) :
    ∃ v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i),
      Submodule.span A (Set.range (fun j : {j : Fin n // j.val < 2} =>
        (L.normLatticeIn D i).mkQ (v j.val))) = ⊤ := by
  obtain ⟨v, hv⟩ := L.normLattice_eq_canonical_basis D i
  refine ⟨v, top_unique ?_⟩
  let B := L.normLatticeIn D i
  let S := Submodule.span A (Set.range (fun j : {j : Fin n // j.val < 2} =>
    B.mkQ (v j.val)))
  have hgen (j : Fin n) : B.mkQ (v j) ∈ S := by
    by_cases hj : j.val < 2
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · have hBj : v j ∈ B := by
        change (v j : Fin n → A) ∈ L.normLattice D.uniformizer i
        rw [hv]
        apply Submodule.subset_span
        refine ⟨j, ?_⟩
        simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
      have hz : B.mkQ (v j) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hBj
      rw [hz]
      exact S.zero_mem
  intro z _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B z
  change B.mkQ x ∈ S
  have he := congrArg (fun y => B.mkQ y) (v.sum_repr x)
  rw [← he, map_sum]
  apply S.sum_mem
  intro j _
  rw [map_smul]
  exact S.smul_mem _ (hgen j)

end LocalDensityMass.BasedLattice
