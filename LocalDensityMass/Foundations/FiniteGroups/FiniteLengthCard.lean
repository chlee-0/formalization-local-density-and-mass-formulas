import LocalDensityMass.Lattice.NormGroupImage
import LocalDensityMass.Foundations.FlatDescent.ResidueScalars
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Nakayama
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Cardinality of a finite module over the valuation ring, applied to the
order of the norm image in the manuscript (line 1251). -/
noncomputable section
universe u
namespace LocalDensityMass

section Finite
variable {A : Type*} [CommRing A]

theorem length_ne_top_of_finite (M : Type u) [AddCommGroup M] [Module A M]
    [Finite M] : Module.length A M ≠ ⊤ := by
  letI : IsNoetherian A M := isNoetherian_of_finite A M
  letI : IsArtinian A M := isArtinian_of_finite (R := A) (M := M)
  exact Module.length_ne_top

end Finite

variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)
local notation "π" => D.uniformizer

include D in
private theorem finite_card_pow_aux (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Finite M],
      Nat.card M = k → Nat.card M = Nat.card κ ^ (Module.length A M).toNat := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M _ _ _ hcard
    by_cases hM : Subsingleton M
    · letI : Subsingleton M := hM
      simp [Module.length_eq_zero]
    · letI : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
      let I : Ideal A := Ideal.span {π}
      let N : Submodule A M := I • (⊤ : Submodule A M)
      have hIjac : I ≤ (⊥ : Ideal A).jacobson := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,
          D.uniformizer_irreducible.maximalIdeal_eq]
      have hN : N ≠ ⊤ := by
        intro he
        have hle : (⊤ : Submodule A M) ≤ I • (⊤ : Submodule A M) := by
          change (⊤ : Submodule A M) ≤ N
          rw [he]
        have hz := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I
          (⊤ : Submodule A M) Module.Finite.fg_top hle hIjac
        exact (top_ne_bot : (⊤ : Submodule A M) ≠ ⊥) hz
      letI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
      haveI : Finite (M ⧸ N) := Finite.of_surjective N.mkQ N.mkQ_surjective
      have hQcard : 1 < Nat.card (M ⧸ N) := by
        letI := Fintype.ofFinite (M ⧸ N)
        simpa only [Nat.card_eq_fintype_card] using
          (Fintype.one_lt_card : 1 < Fintype.card (M ⧸ N))
      have hc := N.card_eq_card_quotient_mul_card
      have hlt : Nat.card N < k := by
        rw [← hcard]
        calc
          Nat.card N = Nat.card N * 1 := (Nat.mul_one _).symm
          _ < Nat.card N * Nat.card (M ⧸ N) :=
            Nat.mul_lt_mul_of_pos_left hQcard Nat.card_pos
          _ = Nat.card M := hc.symm
      have hNc := ih (Nat.card N) hlt N rfl
      have hpi : ∀ x : M, π • x ∈ N := by
        intro x
        exact Submodule.smul_mem_smul
          (Ideal.subset_span (by simp : π ∈ ({π} : Set A)))
          (show x ∈ (⊤ : Submodule A M) from trivial)
      have hk := ResidueScalars.quotient_kernel_annihilates D.reduction
        π D.reduction_kernel N hpi
      letI := D.reduction.toAlgebra
      letI : Module κ (M ⧸ N) :=
        ResidueScalars.module D.reduction D.reduction_surjective hk
      letI : IsScalarTower A κ (M ⧸ N) :=
        ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective hk
      letI : Module.Finite κ (M ⧸ N) :=
        ResidueScalars.finiteModule D.reduction D.reduction_surjective hk
      have hQlen : Module.length A (M ⧸ N) =
          (Module.finrank κ (M ⧸ N) : ℕ∞) := by
        rw [Module.length_eq_of_surjective (R := κ) (S := A) (M := M ⧸ N)
          D.reduction_surjective, Module.length_eq_finrank κ (M ⧸ N)]
      have hQnat : (Module.length A (M ⧸ N)).toNat =
          Module.finrank κ (M ⧸ N) := by
        rw [hQlen]
        rfl
      have hQc : Nat.card (M ⧸ N) = Nat.card κ ^
          (Module.length A (M ⧸ N)).toNat := by
        rw [hQnat]
        exact Module.natCard_eq_pow_finrank
      have hex : Function.Exact N.subtype N.mkQ := by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
      have hlen := Module.length_eq_add_of_exact N.subtype N.mkQ
        (Submodule.subtype_injective N) N.mkQ_surjective hex
      have hnat : (Module.length A M).toNat =
          (Module.length A N).toNat + (Module.length A (M ⧸ N)).toNat := by
        rw [hlen, ENat.toNat_add (length_ne_top_of_finite (A := A) N)
          (length_ne_top_of_finite (A := A) (M ⧸ N))]
      calc
        Nat.card M = Nat.card N * Nat.card (M ⧸ N) := hc
        _ = Nat.card κ ^ (Module.length A N).toNat *
            Nat.card κ ^ (Module.length A (M ⧸ N)).toNat := by rw [hNc, hQc]
        _ = Nat.card κ ^ (Module.length A M).toNat := by rw [hnat, pow_add]

include D in
/-- A finite module has residue cardinality to its intrinsic module length. -/
theorem card_eq_card_residue_pow_length (M : Type u) [AddCommGroup M] [Module A M]
    [Finite M] : Nat.card M = Nat.card κ ^ (Module.length A M).toNat :=
  finite_card_pow_aux D (Nat.card M) M rfl

namespace BasedLattice
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}

theorem normCongruenceQuotient_card (L : BasedLattice A F n) (D : DyadicBase A κ)
    (i : ℕ) :
    Nat.card (L.NormCongruenceQuotient D i) =
      Nat.card κ ^ (L.normCongruenceIndex D i).toNat := by
  letI := L.normCongruenceQuotient_finite D i
  exact card_eq_card_residue_pow_length D (L.NormCongruenceQuotient D i)

/-- The norm-group image has the source order `q^λ_i`. -/
theorem normResidue_range_card (L : BasedLattice A F n) (D : DyadicBase A κ)
    (i : ℕ) :
    Nat.card ((L.normResidue D i).range) =
      Nat.card κ ^ (L.normCongruenceIndex D i).toNat := by
  rw [← L.normCongruenceQuotient_card_eq D i]
  exact L.normCongruenceQuotient_card D i

end BasedLattice
end LocalDensityMass
