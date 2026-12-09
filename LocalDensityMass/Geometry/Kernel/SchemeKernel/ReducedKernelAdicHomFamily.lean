import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelAdicHomLift
import LocalDensityMass.Foundations.FiniteGroups.CyclicPointCoordinates
import LocalDensityMass.Foundations.LocalFields.AdicCyclicFamily
import LocalDensityMass.Geometry.Kernel.Unipotence.ReducedKernelCyclicHom

/-! A prescribed homomorphism of split cyclic labels lifts through every
adic quotient and then through the complete ring. The arbitrary prescribed
homomorphism (including the trivial one) is the input, not an integral
point of prescribed order. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction

variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  [Algebra.FormallySmooth A R]
  {O : Type u} [CommRing O] [Algebra A O]
  (J : Ideal O) (h2 : (2 : O) ∈ J) (l : ℕ) [NeZero l] (hl : l.Prime) (hne : l ≠ 2)
  (x : AdicCyclicFamily.OrderedPoint (A := A) R J l 0)

def reducedKernelstageHom : (n : ℕ) → ReducedKernelQuotientHom (A := A) R J l n
  | 0 => 1
  | n + 1 => CyclicPoint.hom l (AdicCyclicFamily.family (A := A) R J h2 l hl hne x n).val
      (AdicCyclicFamily.family (A := A) R J h2 l hl hne x n).property

theorem reduced_kernelstage_hom_compatible (a b : ℕ) (hab : a ≤ b) (c : Multiplicative (ZMod l)) :
    pointsMap (A := A) R (Ideal.Quotient.factorₐ A ((show J ^ b ≤ J ^ a from Ideal.pow_le_pow_right hab)))
        (reducedKernelstageHom (A := A) R J h2 l hl hne x b c) =
      reducedKernelstageHom (A := A) R J h2 l hl hne x a c := by
  cases a with
  | zero =>
    apply (coordinatesEquiv R).injective
    ext r
    have htop : J ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    letI : Subsingleton (O ⧸ J ^ 0) :=
      htop.symm ▸ (inferInstance : Subsingleton (O ⧸ (⊤ : Ideal O)))
    apply Subsingleton.elim
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hh : (pointsMap (A := A) R (Ideal.Quotient.factorₐ A ((show J ^ (b + 1) ≤ J ^ (a + 1) from Ideal.pow_le_pow_right hab)))).comp
          (reducedKernelstageHom (A := A) R J h2 l hl hne x (b + 1)) =
            reducedKernelstageHom (A := A) R J h2 l hl hne x (a + 1) := by
        apply reduced_kernelcyclic_hom_ext l
        simp only [MonoidHom.comp_apply, reducedKernelstageHom, CyclicPoint.hom_generator]
        have h := congrArg (fun f : R →ₐ[A] O ⧸ J ^ (a + 1) => affineMap f)
          (AdicCyclicFamily.coefficients_compatible (A := A) R J h2 l hl hne x hab)
        simpa only [affineMap_comp, AdicCyclicFamily.coefficients, affineMap_coordinates,
          pointsMap, MonoidHom.coe_mk, OneHom.coe_mk] using h
      exact congrArg (fun f : ReducedKernelQuotientHom (A := A) R J l (a + 1) => f c) hh

theorem reduced_kernellift_quotientHom [IsAdicComplete J O]
    (hTwo : (2 : O) ∈ J) (hPrime : l.Prime) (hOdd : l ≠ 2)
    (χ : ReducedKernelQuotientHom (A := A) R J l 1) :
    ∃ ψ : Multiplicative (ZMod l) →* (affine (A := A) O ⟶ affine (A := A) R),
      ∀ c, pointsMap (A := A) R (Ideal.Quotient.mkₐ A (J ^ 1)) (ψ c) = χ c := by
  rcases reduced_kernelcyclic_hom_generator_order l hPrime χ with h | h
  · refine ⟨1, ?_⟩
    intro c
    rw [MonoidHom.one_apply, map_one, reduced_kernelcyclic_hom_apply l χ c,
      orderOf_eq_one_iff.mp h, one_pow]
  · let x : AdicCyclicFamily.OrderedPoint (A := A) R J l 0 :=
      ⟨χ (Multiplicative.ofAdd (1 : ZMod l)), h⟩
    let χs := reducedKernelstageHom (A := A) R J hTwo l hPrime hOdd x
    let hc := reduced_kernelstage_hom_compatible (A := A) R J hTwo l hPrime hOdd x
    refine ⟨reducedKernelcompletedHom (A := A) R J l χs hc, ?_⟩
    intro c
    rw [reduced_kernelcompleted_hom_reduction]
    have hh : χs 1 = χ := by
      apply reduced_kernelcyclic_hom_ext l
      change CyclicPoint.hom l (χ (Multiplicative.ofAdd (1 : ZMod l))) h
          (Multiplicative.ofAdd (1 : ZMod l)) = χ (Multiplicative.ofAdd (1 : ZMod l))
      exact CyclicPoint.hom_generator l (χ (Multiplicative.ofAdd (1 : ZMod l))) h
    exact congrArg (fun f : ReducedKernelQuotientHom (A := A) R J l 1 => f c) hh

/-- Lift the prescribed homomorphism, with equality on every label for the
residue map, not just the canonical quotient. -/
theorem reduced_kernellift_cyclicHom
    (hPrime : l.Prime) (hOdd : l ≠ 2)
    {E : Type u} [CommRing E] [Algebra A E]
    (ρ : O →ₐ[A] E) (hρ : Function.Surjective ρ)
    [IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (htwo : (2 : O) ∈ RingHom.ker ρ.toRingHom)
    (χ : Multiplicative (ZMod l) →* (affine (A := A) E ⟶ affine (A := A) R)) :
    ∃ ψ : Multiplicative (ZMod l) →* (affine (A := A) O ⟶ affine (A := A) R),
      (pointsMap (A := A) R ρ).comp ψ = χ := by
  let J := RingHom.ker ρ.toRingHom
  let e := (Ideal.quotientEquivAlgOfEq A (pow_one J)).trans
    (Ideal.quotientKerAlgEquivOfSurjective hρ)
  let χ' := (pointsMap (A := A) R e.symm.toAlgHom).comp χ
  obtain ⟨ψ, hψ⟩ := reduced_kernellift_quotientHom (A := A) R J l htwo hPrime hOdd χ'
  refine ⟨ψ, ?_⟩
  apply MonoidHom.ext
  intro c
  have hc : e.toAlgHom.comp (Ideal.Quotient.mkₐ A (J ^ 1)) = ρ := by
    ext r
    rfl
  have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id A E := by
    ext r
    exact e.apply_symm_apply r
  have h := congrArg (pointsMap (A := A) R e.toAlgHom) (hψ c)
  change pointsMap (A := A) R e.toAlgHom (pointsMap (A := A) R (Ideal.Quotient.mkₐ A (J ^ 1)) (ψ c)) =
    pointsMap (A := A) R e.toAlgHom (pointsMap (A := A) R e.symm.toAlgHom (χ c)) at h
  rw [reduced_kernelpoints_map_comp, hc, reduced_kernelpoints_map_comp, hid] at h
  have hi : affineMap (AlgHom.id A E) = 𝟙 (affine (A := A) E) := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of E)) = 𝟙 _
    rw [Spec.map_id]
  change pointsMap (A := A) R ρ (ψ c) = χ c
  change pointsMap (A := A) R ρ (ψ c) = affineMap (AlgHom.id A E) ≫ χ c at h
  rwa [hi, Category.id_comp] at h

end LocalDensityMass.Manuscript.Section05
