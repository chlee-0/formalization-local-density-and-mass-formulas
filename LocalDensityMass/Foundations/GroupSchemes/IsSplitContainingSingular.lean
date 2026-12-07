import LocalDensityMass.Foundations.OrthogonalGroups.FiniteQuadraticOrders
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A split halfspace can be chosen through any specified singular
vector. This is the containing-vector step for the polar-complement
construction. No Witt extension or orthogonal-group transitivity is used. -/
noncomputable section
open Module Submodule
namespace LocalDensityMass
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

private theorem singular_submodule_finrank_le_half (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (S : Submodule k V)
    (hS : ∀ s : S, Q (s : V) = 0) : finrank k S ≤ finrank k V / 2 := by
  have hle : S ≤ LinearMap.BilinForm.orthogonal Q.polarBilin S := by
    intro x hx y hy
    change Q (y + x) - Q y - Q x = 0
    rw [hS ⟨y + x, S.add_mem hy hx⟩, hS ⟨y, hy⟩, hS ⟨x, hx⟩]
    ring
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := Q.polarBilin) S
  rw [LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1, inf_bot_eq,
    finrank_bot, add_zero] at hd
  have hm := Submodule.finrank_mono hle
  omega

/-- The Q-zero halfspace may contain any given singular vector,
including zero. The ambient zero-dimensional case is included. -/
theorem isSplit_exists_singularHalfspace_containing [CharP k 2]
    (Q : QuadraticForm k V) (r : ℕ) (hB : Q.polarBilin.Nondegenerate)
    (hdim : finrank k V = 2 * r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) (v : V) (hv : Q v = 0) :
    ∃ W : Submodule k V, finrank k W = r ∧ (∀ w : W, Q (w : V) = 0) ∧ v ∈ W := by
  classical
  obtain ⟨W, hWd, hW⟩ := hsplit
  have hWr : finrank k W = r := by simpa [hdim] using hWd
  by_cases hvW : v ∈ W
  · exact ⟨W, hWr, hW, hvW⟩
  let l : W →ₗ[k] k := (Q.polarBilin v).comp W.subtype
  let A : Submodule k V := l.ker.map W.subtype
  let S : Submodule k V := A ⊔ span k ({v} : Set V)
  have hAW : A ≤ W := by
    rintro x ⟨w, _, rfl⟩
    exact w.property
  have hvA : v ∉ A := fun h => hvW (hAW h)
  have hSd : finrank k S = finrank k A + 1 :=
    Submodule.finrank_sup_span_singleton hvA
  have hAd : finrank k A = finrank k l.ker :=
    Submodule.finrank_map_subtype_eq W l.ker
  have hnull := LinearMap.finrank_range_add_finrank_ker l
  have hrange : finrank k l.range ≤ 1 := by
    simpa using (Submodule.finrank_le l.range)
  have hlow : r ≤ finrank k S := by omega
  have hS : ∀ s : S, Q (s : V) = 0 := by
    intro s
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp s.property
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨w, hw, hwa⟩ := Submodule.mem_map.mp ha
    have hlw : Q.polarBilin v (w : V) = 0 := by
      change l w = 0 at hw
      exact hw
    have hpol : QuadraticMap.polar Q (w : V) v = 0 :=
      (QuadraticMap.polar_comm Q (w : V) v).trans hlw
    change Q (s : V) = 0
    rw [← hab, ← hwa, ← ht]
    change Q ((w : V) + t • v) = 0
    rw [QuadraticMap.map_add Q, Q.map_smul,
      hW w, hv, smul_zero, zero_add, zero_add,
      QuadraticMap.polar_smul_right, hpol, smul_zero]
  have hupp := singular_submodule_finrank_le_half Q hB S hS
  have hSr : finrank k S = r := by omega
  exact ⟨S, hSr, hS, Submodule.mem_sup_right (mem_span_singleton_self v)⟩

end LocalDensityMass

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even residual quotient has a singular halfspace
through the given singular vector. Full polar regularity is derived internally. -/
theorem density_residualEven_exists_singularHalfspace (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i))
    (v : L.Residual D i)
    (hv : letI := L.residualModule D i; L.residualQuadratic D i v = 0) :
    letI := L.residualModule D i
    ∃ W : Submodule κ (L.Residual D i),
      finrank κ W = L.residualDimension D i / 2 ∧
      (∀ w : W, L.residualQuadratic D i (w : L.Residual D i) = 0) ∧ v ∈ W := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2 * (L.residualDimension D i / 2)
    omega
  have he : Even (finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) he
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact isSplit_exists_singularHalfspace_containing (L.residualQuadratic D i) _
    hB hd hsplit v hv

end LocalDensityMass.BasedLattice
