import LocalDensityMass.Foundations.FiniteGroups.CyclicPointCoordinates

/-! Cyclic homomorphisms in the split case of Conrad's Corollary B.3.5, as used
in the proof of unipotence of the reduced kernel. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section05

universe u

theorem reduced_kernelcyclic_generator_pow (l : ℕ) [NeZero l]
    (c : Multiplicative (ZMod l)) :
    (Multiplicative.ofAdd (1 : ZMod l)) ^ c.toAdd.val = c := by
  change c.toAdd.val • (1 : ZMod l) = c.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem reduced_kernelcyclic_generator_pow_order (l : ℕ) [NeZero l] :
    (Multiplicative.ofAdd (1 : ZMod l)) ^ l = 1 := by
  change l • (1 : ZMod l) = 0
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]

theorem reduced_kernelcyclic_hom_apply {G : Type u} [Group G] (l : ℕ) [NeZero l]
    (χ : Multiplicative (ZMod l) →* G) (c : Multiplicative (ZMod l)) :
    χ c = χ (Multiplicative.ofAdd (1 : ZMod l)) ^ c.toAdd.val := by
  conv_lhs => rw [← reduced_kernelcyclic_generator_pow l c]
  rw [map_pow]

theorem reduced_kernelcyclic_hom_ext {G : Type u} [Group G] (l : ℕ) [NeZero l]
    (χ ψ : Multiplicative (ZMod l) →* G)
    (h : χ (Multiplicative.ofAdd (1 : ZMod l)) =
      ψ (Multiplicative.ofAdd (1 : ZMod l))) : χ = ψ := by
  apply MonoidHom.ext
  intro c
  rw [reduced_kernelcyclic_hom_apply l χ c, reduced_kernelcyclic_hom_apply l ψ c, h]

theorem reduced_kernelcyclic_hom_generator_order {G : Type u} [Group G] (l : ℕ) [NeZero l]
    (hl : l.Prime) (χ : Multiplicative (ZMod l) →* G) :
    orderOf (χ (Multiplicative.ofAdd (1 : ZMod l))) = 1 ∨
      orderOf (χ (Multiplicative.ofAdd (1 : ZMod l))) = l := by
  apply (Nat.dvd_prime hl).mp
  rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, reduced_kernelcyclic_generator_pow_order, map_one]

end LocalDensityMass.Manuscript.Section05
