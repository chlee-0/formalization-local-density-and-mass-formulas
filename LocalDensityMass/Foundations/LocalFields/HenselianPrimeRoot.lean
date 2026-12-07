import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelPrimeField

/-! Simple-root Hensel lifts and uniqueness for primitive prime roots.
Exact scalar order is proved; group-scheme torsion lifting remains separate. -/
noncomputable section
open scoped BigOperators
open Polynomial IsLocalRing
universe u
namespace LocalDensityMass.HenselianPrimeRoot
variable {O E : Type u} [CommRing O] [IsLocalRing O] [Field E]
  (ρ : O →+* E) (hk : RingHom.ker ρ = maximalIdeal O)
include hk

/-- The exact local residue kernel reflects every nonzero scalar to a unit. -/
theorem isUnit_of_nonzero {a : O} (ha : ρ a ≠ 0) : IsUnit a := by
  by_contra h
  have hm : a ∈ maximalIdeal O := h
  rw [← hk] at hm
  exact ha hm

/-- The divided difference is a unit whenever both points have the same
nonzero residue and the exponent is invertible in the residue field. -/
theorem root_unique (l : ℕ) (hc : (l : E) ≠ 0) (z : E) (hz : z ≠ 0)
    {a b : O} (ha : a ^ l = 1) (hb : b ^ l = 1) (hra : ρ a = z) (hrb : ρ b = z) : a = b := by
  let s : O := ∑ i ∈ Finset.range l, a ^ i * b ^ (l - 1 - i)
  have hs : ρ s = (l : E) * z ^ (l - 1) := by
    dsimp only [s]
    rw [map_sum]
    have he : (∑ i ∈ Finset.range l, ρ (a ^ i * b ^ (l - 1 - i))) =
        ∑ _i ∈ Finset.range l, z ^ (l - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul,map_pow,map_pow,hra,hrb,← pow_add]
      congr 1
      have hi' := Finset.mem_range.mp hi
      omega
    rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hu : IsUnit s := isUnit_of_nonzero ρ hk (hs ▸ mul_ne_zero hc (pow_ne_zero _ hz))
  have h := geom_sum₂_mul a b l
  change s * (a - b) = a ^ l - b ^ l at h
  rw [ha,hb,sub_self] at h
  have he : a - b = 0 := hu.mul_left_cancel (h.trans (mul_zero s).symm)
  exact sub_eq_zero.mp he

/-- All distinct character scalar differences are units in the same integral
ring, through exact residue order and the old reduction map. -/
theorem powerDifference_isUnit {l : ℕ} {z : E} (hz : orderOf z = l)
    {a : O} (hra : ρ a = z) (i j : Fin l) (hne : i ≠ j) :
    IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)) := by
  apply isUnit_of_nonzero ρ hk
  intro h
  have he : z ^ (i : ℕ) = z ^ (j : ℕ) := sub_eq_zero.mp (by
    simpa only [map_sub,map_pow,hra] using h)
  have hi : (i : ℕ) < orderOf z := by simpa only [hz] using i.isLt
  have hj : (j : ℕ) < orderOf z := by simpa only [hz] using j.isLt
  exact hne (Fin.ext (pow_injOn_Iio_orderOf hi hj he))

variable [IsAdicComplete (maximalIdeal O) O]
/-- The polynomial X^l-1 has a unique Hensel lift of each prime-order residue scalar, with exact order and unit derived internally. -/
theorem existsUnique_lift (hρ : Function.Surjective ρ) (l : ℕ) (hl : l.Prime)
    (hc : (l : E) ≠ 0) (z : E) (hz : orderOf z = l) :
    ∃! a : O, a ^ l = 1 ∧ ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
      ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)) := by
  have hzpow : z ^ l = 1 := hz ▸ pow_orderOf_eq_one z
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne_zero] at hzpow
    exact zero_ne_one hzpow
  have hz1 : z ≠ 1 := by
    intro h
    rw [h,orderOf_one] at hz
    exact hl.ne_one hz.symm
  obtain ⟨a₀,ha₀⟩ := hρ z
  let f : Polynomial O := X ^ l - 1
  have hf : f.Monic := by
    exact monic_X_pow_sub_C (1 : O) hl.ne_zero
  have hv : f.eval a₀ ∈ maximalIdeal O := by
    rw [← hk]
    change ρ (f.eval a₀) = 0
    simp [f,ha₀,hzpow]
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal O) (f.derivative.eval a₀)) := by
    apply (isUnit_of_nonzero ρ hk ?_).map (Ideal.Quotient.mk (maximalIdeal O))
    have he : ρ (f.derivative.eval a₀) = (l : E) * z ^ (l - 1) := by
      simp [f,derivative_pow,ha₀]
    rw [he]
    exact mul_ne_zero hc (pow_ne_zero _ hz0)
  obtain ⟨a,ha,hred⟩ := HenselianRing.is_henselian f hf a₀ hv hd
  have hap : a ^ l = 1 := sub_eq_zero.mp (by simpa [f,IsRoot.def] using ha)
  have har : ρ a = z := by
    have hh : ρ (a - a₀) = 0 := by
      change a - a₀ ∈ RingHom.ker ρ
      rw [hk]
      exact hred
    rw [map_sub,sub_eq_zero,ha₀] at hh
    exact hh
  letI : Fact l.Prime := ⟨hl⟩
  have ha1 : a ≠ 1 := by
    intro h
    apply hz1
    rw [← har,h,map_one]
  have hao : orderOf a = l := orderOf_eq_prime hap ha1
  have hau : IsUnit a := isUnit_of_nonzero ρ hk (har ▸ hz0)
  refine ⟨a,⟨hap,har,hao,hau,?_⟩,?_⟩
  · intro i j hij
    exact powerDifference_isUnit ρ hk hz har i j hij
  · intro b hb
    exact root_unique ρ hk l hc z hz0 hb.1 hap hb.2.1 har
end LocalDensityMass.HenselianPrimeRoot
