import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelResiduePresentation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Descend the same presentation's coefficient injectivity through the
injective image algebra map. Nilpotent augmentation is an explicit CASE. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCoordinates
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)]

theorem residue_presentation_injective (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) :
    Function.Injective (Finsupp.linearCombination B (residueLift (k := k) B R)) := by
  obtain ⟨b, hb⟩ := exists_baseLift_basis (k := k) B R hn
  have hf : Function.Injective (Finsupp.linearCombination R (baseLift (k := k) B R)) := by
    have he : Finsupp.linearCombination R (baseLift (k := k) B R) = b.repr.symm.toLinearMap := by
      ext i
      simpa using (hb i).symm
    rw [he]
    exact b.repr.symm.injective
  let m : (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ B) →ₗ[B]
      (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R) :=
    Finsupp.mapRange.linearMap (Algebra.ofId B R).toLinearMap
  have hc : ((Finsupp.linearCombination R (baseLift (k := k) B R)).restrictScalars B).comp m =
      (TensorProduct.mk B R R 1).comp (Finsupp.linearCombination B (residueLift (k := k) B R)) := by
    ext i
    simp [m, baseLift]
  intro x y h
  apply Finsupp.mapRange_injective (algebraMap B R) (map_zero _) hi
  apply hf
  calc
    Finsupp.linearCombination R (baseLift (k := k) B R) (m x) =
        1 ⊗ₜ[B] Finsupp.linearCombination B (residueLift (k := k) B R) x := LinearMap.congr_fun hc x
    _ = 1 ⊗ₜ[B] Finsupp.linearCombination B (residueLift (k := k) B R) y := congrArg (fun z => 1 ⊗ₜ[B] z) h
    _ = Finsupp.linearCombination R (baseLift (k := k) B R) (m y) := (LinearMap.congr_fun hc y).symm

/-- Same family is a B-basis, without a basis certificate. -/
theorem exists_residueLift_basis (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) :
    ∃ b : Module.Basis (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) B R,
      ∀ i, b i = residueLift (k := k) B R i := by
  let E := LinearEquiv.ofBijective (Finsupp.linearCombination B (residueLift (k := k) B R))
    ⟨residue_presentation_injective (k := k) B R hi hn, residue_presentation_surjective (k := k) B R hn⟩
  refine ⟨Module.Basis.ofRepr E.symm, ?_⟩
  intro i
  change E (Finsupp.single i 1) = residueLift (k := k) B R i
  change Finsupp.linearCombination B (residueLift (k := k) B R) (Finsupp.single i 1) = _
  simp

/-- Freeness and faithful flatness of the injection in the
nilpotent augmentation CASE. Nontriviality is supplied by its group counit. -/
theorem free_faithfullyFlat_of_nilpotent (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) : Module.Free B R ∧ Module.FaithfullyFlat B R := by
  obtain ⟨b, _⟩ := exists_residueLift_basis (k := k) B R hi hn
  letI := Module.Free.of_basis b
  letI : Nontrivial R := (counit (A := k) R).toRingHom.domain_nontrivial
  exact ⟨inferInstance, inferInstance⟩

/-- Same scheme projection is flat and surjective, with no smooth
TARGET hypothesis or finite-image reducedness inference. -/
theorem projection_flat_surjective_of_nilpotent (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) :
    Flat (projection (k := k) B R).left ∧ Surjective (projection (k := k) B R).left := by
  letI : Module.FaithfullyFlat B R := (free_faithfullyFlat_of_nilpotent (k := k) B R hi hn).2
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap B R))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap B R)))
  exact (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

theorem projection_gamma_faithfullyFlat_of_nilpotent (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : augmentation (k := k) B ^ n = ⊥) :
    (NaiveOrthogonal.globalPullback (projection (k := k) B R)).toRingHom.FaithfullyFlat := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    (projection_flat_surjective_of_nilpotent (k := k) B R hi hn)

end LocalDensityMass.AffineKernelCoordinates
