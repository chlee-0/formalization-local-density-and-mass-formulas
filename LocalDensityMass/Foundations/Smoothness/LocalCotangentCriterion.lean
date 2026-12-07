import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A relative cotangent criterion at a local ring

For algebras `R → A → S` with `A` and `S` formally smooth and essentially of
finite type over `R`, and `S` local, injectivity of the fibre map
`L ⊗[S] (S ⊗[A] Ω[A⁄R]) → L ⊗[S] Ω[S⁄R]` (for a field `L` over `S` that kills
the maximal ideal) gives `Algebra.FormallySmooth A S`. The proof uses the
Jacobi–Zariski sequence (Stacks 00S2) and the local split-injectivity criterion.
-/

open TensorProduct KaehlerDifferential IsLocalRing

namespace LocalDensityMass.Foundations.Smoothness

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]

attribute [local instance] Module.finitePresentation_of_projective in
/-- Residue-field form of the relative cotangent criterion. -/
theorem formallySmooth_of_injective_residueField [IsLocalRing S]
    [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]
    [Algebra.FormallySmooth R S] [Algebra.EssFiniteType R S]
    (h : Function.Injective ((mapBaseChange R A S).lTensor (ResidueField S))) :
    Algebra.FormallySmooth A S := by
  have : Module.Free S (S ⊗[A] Ω[A⁄R]) := Module.free_of_flat_of_isLocalRing
  have : Module.Free S Ω[S⁄R] := Module.free_of_flat_of_isLocalRing
  obtain ⟨l', hl'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective
    (mapBaseChange R A S)).mpr h
  have hinj : Function.Injective (mapBaseChange R A S) :=
    Function.HasLeftInverse.injective ⟨l', fun x => LinearMap.congr_fun hl' x⟩
  have hfree : Module.Free S Ω[S⁄A] :=
    Module.free_of_lTensor_residueField_injective (mapBaseChange R A S) (map R A S S)
      (map_surjective R A S) (exact_mapBaseChange_map R A S) h
  have hδ : Function.Injective (Algebra.H1Cotangent.δ R A S) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := ((Algebra.H1Cotangent.exact_map_δ R A S) z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  refine ⟨inferInstance, ⟨fun x y => ?_⟩⟩
  have key : ∀ z : Algebra.H1Cotangent A S, z = 0 := by
    intro z
    apply hδ
    apply hinj
    rw [map_zero, map_zero]
    exact ((Algebra.H1Cotangent.exact_δ_mapBaseChange R A S) _).mpr ⟨z, rfl⟩
  rw [key x, key y]

/-- Field form: any field `L` over the local ring `S` killing its maximal ideal. -/
theorem formallySmooth_of_injective_field [IsLocalRing S]
    [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]
    [Algebra.FormallySmooth R S] [Algebra.EssFiniteType R S]
    (L : Type*) [Field L] [Algebra S L]
    (hL : maximalIdeal S ≤ RingHom.ker (algebraMap S L))
    (h : Function.Injective ((mapBaseChange R A S).lTensor L)) :
    Algebra.FormallySmooth A S := by
  apply formallySmooth_of_injective_residueField (R := R)
  let f : ResidueField S →ₐ[S] L := Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) hL
  let := f.toAlgebra
  have : IsScalarTower S (ResidueField S) L := .of_algebraMap_eq' f.comp_algebraMap.symm
  let e₁ := AlgebraTensorModule.cancelBaseChange S (ResidueField S) L L Ω[S⁄R]
  let e₂ := AlgebraTensorModule.cancelBaseChange S (ResidueField S) L L (S ⊗[A] Ω[A⁄R])
  have hconj : ∀ v, ((mapBaseChange R A S).baseChange (ResidueField S)).lTensor L v =
      e₁.symm ((mapBaseChange R A S).lTensor L (e₂ v)) := by
    intro v
    rw [LinearEquiv.eq_symm_apply]
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l w =>
      induction w using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul c m => simp [e₁, e₂]
  have hbc : Function.Injective ((mapBaseChange R A S).baseChange (ResidueField S)) := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective (ResidueField S) L]
    intro a b hab
    rw [hconj, hconj] at hab
    exact e₂.injective (h (e₁.symm.injective hab))
  rwa [LinearMap.baseChange_eq_lTensor] at hbc


section DerivationLift

variable {L : Type*} [Field L] [Algebra S L] [Algebra A L] [Algebra R L]
  [IsScalarTower A S L] [IsScalarTower R S L] [IsScalarTower R A L]

/-- If every `R`-derivation `A → L` extends through `A → S`, then the fibre
map `L ⊗[S] (S ⊗[A] Ω[A⁄R]) → L ⊗[S] Ω[S⁄R]` is injective. This is the dual
form of tangent-space surjectivity. -/
theorem injective_lTensor_of_derivation_lift
    (hD : ∀ D : Derivation R A L, ∃ D' : Derivation R S L,
      ∀ a, D' (algebraMap A S a) = D a) :
    Function.Injective ((mapBaseChange R A S).lTensor L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [← Module.forall_dual_apply_eq_zero_iff L v]
  intro ℓ
  let g : Ω[A⁄R] →ₗ[A] L :=
    (((ℓ.restrictScalars S) ∘ₗ (TensorProduct.mk S L (S ⊗[A] Ω[A⁄R]) 1)).restrictScalars A)
      ∘ₗ (TensorProduct.mk A S Ω[A⁄R] 1)
  obtain ⟨D', hD'⟩ := hD (g.compDer (KaehlerDifferential.D R A))
  let g' : Ω[S⁄R] →ₗ[S] L := D'.liftKaehlerDifferential
  let ℓ' : L ⊗[S] Ω[S⁄R] →ₗ[L] L := LinearMap.liftBaseChange L g'
  have hm : ∀ m : Ω[A⁄R], g' (KaehlerDifferential.map R R A S m) = g m := by
    intro m
    have : (g'.restrictScalars A) ∘ₗ KaehlerDifferential.map R R A S = g := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      simp [g', hD']
    exact congr($this m)
  have key : ∀ u, ℓ' ((mapBaseChange R A S).lTensor L u) = ℓ u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l n =>
      induction n using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul s m =>
        have e1 : (l ⊗ₜ[S] (s ⊗ₜ[A] m) : L ⊗[S] (S ⊗[A] Ω[A⁄R])) =
            (l * algebraMap S L s) • ((1 : L) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] m)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def,
            TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        conv_rhs => rw [e1, LinearMap.map_smul, smul_eq_mul]
        simp only [LinearMap.lTensor_tmul, mapBaseChange_tmul, ℓ', LinearMap.liftBaseChange_tmul,
          LinearMap.map_smul, hm]
        simp only [g, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
          LinearMap.coe_restrictScalars, smul_eq_mul, Algebra.smul_def]
        ring
  rw [← key, hv, map_zero]

end DerivationLift

end LocalDensityMass.Foundations.Smoothness
