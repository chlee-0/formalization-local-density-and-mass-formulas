import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The spanning half of the commutative restricted PBW argument.
The index set is arbitrary. Removing a repeated factor strictly reduces
the finite set used by the induction; no finite stable set is assumed. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.SquarefreeSpanning
universe u
variable {k T I : Type u} [CommRing k] [CommRing T] [Algebra k T]

def word (x : I → T) (s : Finset I) : T := ∏ i ∈ s, x i
def carrier (x : I → T) : Submodule k T := Submodule.span k (Set.range (word x))

theorem word_mem (x : I → T) (s : Finset I) : word x s ∈ carrier (k := k) x :=
  Submodule.subset_span ⟨s,rfl⟩

/-- One repeated factor is replaced by its full linear expression. -/
theorem generator_mul_word_mem (x : I → T)
    (hsq : ∀ i, x i^2 ∈ Submodule.span k (Set.range x)) (s : Finset I) :
    ∀ i, x i * word x s ∈ carrier (k := k) x := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro i
    by_cases hi : i ∈ s
    · have hmul : ∀ z ∈ Submodule.span k (Set.range x),
          z * word x (s.erase i) ∈ carrier (k := k) x := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨j,rfl⟩ := hz
          exact ih (s.erase i) (Finset.erase_ssubset hi) j
        | zero => simpa only [zero_mul] using (carrier (k := k) x).zero_mem
        | add a b _ _ ha hb =>
          simpa only [add_mul] using (carrier (k := k) x).add_mem ha hb
        | smul c a _ ha =>
          simpa only [smul_mul_assoc] using (carrier (k := k) x).smul_mem c ha
      have he : word x s = x i * word x (s.erase i) :=
        (Finset.mul_prod_erase s x hi).symm
      rw [he,← mul_assoc,← pow_two]
      exact hmul _ (hsq i)
    · simpa only [word,Finset.prod_insert hi] using word_mem (k := k) x (insert i s)

theorem generator_mul_mem (x : I → T)
    (hsq : ∀ i, x i^2 ∈ Submodule.span k (Set.range x)) (i : I)
    {z : T} (hz : z ∈ carrier (k := k) x) : x i * z ∈ carrier (k := k) x := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,rfl⟩ := hz
    exact generator_mul_word_mem x hsq s i
  | zero => simpa only [mul_zero] using (carrier (k := k) x).zero_mem
  | add a b _ _ ha hb =>
    simpa only [mul_add] using (carrier (k := k) x).add_mem ha hb
  | smul c a _ ha =>
    simpa only [mul_smul_comm] using (carrier (k := k) x).smul_mem c ha

/-- Every entire polynomial image is a linear combination of squarefree words. -/
theorem polynomial_mem (q : MvPolynomial I k →ₐ[k] T)
    (hsq : ∀ i, q (MvPolynomial.X i)^2 ∈
      Submodule.span k (Set.range fun j => q (MvPolynomial.X j))) (p : MvPolynomial I k) :
    q p ∈ carrier (k := k) (fun i => q (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : q (MvPolynomial.C c) = algebraMap k T c := q.commutes c
    rw [hc]
    simpa only [word,Finset.prod_empty,Algebra.smul_def,mul_one] using
      (carrier (k := k) (fun i => q (MvPolynomial.X i))).smul_mem c
        (word_mem (k := k) (fun i => q (MvPolynomial.X i)) ∅)
  | add p r hp hr => simpa only [map_add] using (carrier (k := k) _).add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul,mul_comm]
    exact generator_mul_mem _ hsq i hp

theorem span_eq_top (q : MvPolynomial I k →ₐ[k] T)
    (hsq : ∀ i, q (MvPolynomial.X i)^2 ∈
      Submodule.span k (Set.range fun j => q (MvPolynomial.X j)))
    (hq : Function.Surjective q) :
    carrier (k := k) (fun i => q (MvPolynomial.X i)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := hq z
  exact polynomial_mem q hsq p

theorem linearCombination_surjective (q : MvPolynomial I k →ₐ[k] T)
    (hsq : ∀ i, q (MvPolynomial.X i)^2 ∈
      Submodule.span k (Set.range fun j => q (MvPolynomial.X j)))
    (hq : Function.Surjective q) :
    Function.Surjective (Finsupp.linearCombination k (word (fun i => q (MvPolynomial.X i)))) := by
  rw [← LinearMap.range_eq_top,Finsupp.range_linearCombination]
  exact span_eq_top q hsq hq

end LocalDensityMass.SquarefreeSpanning
