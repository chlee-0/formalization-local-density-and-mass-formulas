import LocalDensityMass.Lattice.GeometricHyperbolicSplitting
import LocalDensityMass.Foundations.OrthogonalGroups.FiniteTraceBinaryPlane

/-! Character sums through the true polar complement of a singular pair.
Only the normalized pair is supplied. All finite carriers and coordinates are internal. -/
noncomputable section
open scoped BigOperators
open Module Submodule

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every nonzero-scalar sum factors by q across the hyperbolic complement.
No splitness, chosen basis, coordinate equivalence or count certificate is assumed. -/
theorem sum_quadratic_hyperbolicComplement (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (e f : V)
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1)
    (t : k) (ht : t ≠ 0) :
    let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    letI : Fintype C := Module.fintypeOfFintype (Module.finBasis k C)
    (∑ v : V, character k (t * Q v)) =
      (Nat.card k : ℂ) * ∑ c : C, character k (t * Q (c : V)) := by
  classical
  let P := span k ({e,f} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  letI : Fintype C := Module.fintypeOfFintype (Module.finBasis k C)
  have hem : e ∈ P := subset_span (by simp)
  have hfm : f ∈ P := subset_span (by simp)
  have hee : Q.polarBilin e e = 0 := Quadratic.polar_isAlt Q e
  have hff : Q.polarBilin f f = 0 := Quadratic.polar_isAlt Q f
  have hfe : Q.polarBilin f e = 1 := (QuadraticMap.polar_comm Q f e).trans hef
  have hp (a b : k) (c : C) : Q.polarBilin e (a • e + b • f + (c : V)) = b := by
    have hce : Q.polarBilin e (c : V) = 0 := c.property e hem
    simp only [map_add, map_smul, hee, hef, hce, smul_zero, zero_add, add_zero,
      smul_eq_mul, mul_one, mul_zero]
  have hq (a b : k) (c : C) : Q.polarBilin f (a • e + b • f + (c : V)) = a := by
    have hcf : Q.polarBilin f (c : V) = 0 := c.property f hfm
    simp only [map_add, map_smul, hfe, hff, hcf, smul_zero, zero_add, add_zero,
      smul_eq_mul, mul_one, mul_zero]
  let F : (k × k) × C → V := fun z => z.1.1 • e + z.1.2 • f + (z.2 : V)
  have hinj : Function.Injective F := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
    change a • e + b • f + (c : V) = a' • e + b' • f + (c' : V) at h
    have hb : b = b' := by simpa only [hp] using congrArg (Q.polarBilin e) h
    have ha : a = a' := by simpa only [hq] using congrArg (Q.polarBilin f) h
    subst a'
    subst b'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have hsurj : Function.Surjective F := by
    intro v
    obtain ⟨a,b,c,hv,_⟩ := Quadratic.hyperbolic_pair_coordinates Q hB e f he hf hef v
    exact ⟨((a,b),c), hv.symm⟩
  let E : (k × k) × C ≃ V := Equiv.ofBijective F ⟨hinj,hsurj⟩
  have hQF (z : (k × k) × C) : Q (F z) = z.1.1 * z.1.2 + Q (z.2 : V) := by
    rcases z with ⟨⟨a,b⟩,c⟩
    have hpol : QuadraticMap.polar Q (a • e + b • f) (c : V) = 0 := by
      change Q.polarBilin (a • e + b • f) (c : V) = 0
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        c.property e hem, c.property f hfm, smul_zero, zero_add]
    change Q (a • e + b • f + (c : V)) = _
    rw [QuadraticMap.map_add Q, hpol, add_zero,
      Quadratic.hyperbolic_pair_quadratic Q e f he hf hef]
  calc
    (∑ v : V, character k (t * Q v)) =
        ∑ z : (k × k) × C, character k (t * Q (E z)) :=
      (E.sum_comp (fun v : V => character k (t * Q v))).symm
    _ = ∑ p : k × k, ∑ c : C,
        character k (t * (p.1 * p.2)) * character k (t * Q (c : V)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p hp'
      apply Finset.sum_congr rfl
      intro c hc'
      change character k (t * Q (F (p,c))) = _
      rw [hQF, mul_add, AddChar.map_add_eq_mul]
    _ = (∑ p : k × k, character k (t * (p.1 * p.2))) *
        ∑ c : C, character k (t * Q (c : V)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp'
      rw [Finset.mul_sum]
    _ = (Nat.card k : ℂ) * ∑ c : C, character k (t * Q (c : V)) := by
      congr 1
      rw [Fintype.sum_prod_type]
      simpa only [zero_mul, zero_add, add_zero, AddChar.map_zero_eq_one, mul_one] using
        sum_binary_of_ne_zero k 0 0 t ht

end LocalDensityMass.FiniteTrace
