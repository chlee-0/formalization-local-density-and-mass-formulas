import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitChartSpecialization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict

/-! The least weight component as a specialization of the orbit. -/

noncomputable section

open AlgebraicGeometry Multiplicative TauCeti TauCeti.Comodule
namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CocharacterOrbitSpecialization

open ProjectiveOrbitChartSpecialization

universe u

private def powerCharacter {A X : Type*} [CommRing A] [CommMonoid X]
    (σ : X →* Multiplicative ℤ) (t : Aˣ) : X →* A where
  toFun x := ((t ^ (σ x).toAdd : Aˣ) : A)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    change (↑(t ^ ((σ x).toAdd + (σ y).toAdd)) : A) = _
    rw [zpow_add, Units.val_mul]

private theorem power_normalize {A : Type*} [CommRing A] (t : Aˣ) (a b : ℤ) (hab : a ≤ b) :
    (↑(t ^ b) : A) = (↑(t ^ a) : A) * (t : A) ^ (b - a).toNat := by
  have h : a + ((b - a).toNat : ℤ) = b := by omega
  have hu : t ^ b = t ^ a * t ^ (b - a).toNat := by
    rw [← zpow_natCast, ← zpow_add, h]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg (fun u : Aˣ => (u : A)) hu

section Coefficients

variable {k H M X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] [CommGroup X]
variable {A : Type u} [CommRing A] [Algebra k A]

/-- Evaluate the cocharacter associated to the character pairing at a unit. -/
def cocharacterPoint (π : H →ₐc[k] MonoidAlgebra k X)
    (σ : X →* Multiplicative ℤ) (t : Aˣ) : H →ₐ[k] A :=
  (MonoidAlgebra.lift k A X (powerCharacter σ t)).comp (π : H →ₐ[k] MonoidAlgebra k X)

/-- On a weight vector the matrix coefficient is its dual evaluation
times the corresponding cocharacter power. -/
theorem cocharacterPoint_matrixCoefficient (π : H →ₐc[k] MonoidAlgebra k X)
    (σ : X →* Multiplicative ℤ) (t : Aˣ) (χ : X) (v : M) (φ : Module.Dual k M)
    (hv : v ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ) :
    cocharacterPoint π σ t (matrixCoefficient (C := H) φ v) =
      algebraMap k A (φ v) * (↑(t ^ (σ χ).toAdd) : A) := by
  have hc : π (matrixCoefficient (C := H) φ v) = φ v • MonoidAlgebra.single χ (1 : k) := by
    have hcore := (CoalgHom.matrixCoefficient_corestrict π.toCoalgHom φ v).symm
    letI : Comodule k (MonoidAlgebra k X) M := Comodule.Corestrict (M := M) π.toCoalgHom
    change π (matrixCoefficient (C := H) φ v) =
      matrixCoefficient (C := MonoidAlgebra k X) φ v at hcore
    rw [hcore, matrixCoefficient_def, Comodule.corestrict_coact_apply,
      DiagonalizableGroup.mem_weightSpace.mp hv, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.lid_tmul]
  change MonoidAlgebra.lift k A X (powerCharacter σ t) (π (matrixCoefficient (C := H) φ v)) = _
  rw [hc, map_smul, MonoidAlgebra.lift_single, one_smul, Algebra.smul_def]
  rfl

end Coefficients

variable {k M : Type u} {I : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype I]

private def polynomialCoordinates (v₀ : M) (v : I → M) (n : I → ℕ) :
    SymmetricAlgebra k (Module.Dual k M) →ₐ[k] Polynomial k :=
  let ev (x : M) :=
    (Polynomial.CAlgHom : k →ₐ[k] Polynomial k).toLinearMap.comp (Module.Dual.eval k M x)
  SymmetricAlgebra.lift (ev v₀ + ∑ i, ((Polynomial.X : Polynomial k) ^ n i) • ev (v i))

private theorem polynomialCoordinates_ι (v₀ : M) (v : I → M) (n : I → ℕ) (φ : Module.Dual k M) :
    polynomialCoordinates v₀ v n (SymmetricAlgebra.ι k (Module.Dual k M) φ) =
      Polynomial.C (φ v₀) + ∑ i, Polynomial.X ^ n i * Polynomial.C (φ (v i)) := by
  simp [polynomialCoordinates, smul_eq_mul]

private theorem normalized_at_zero (v₀ : M) (v : I → M) (n : I → ℕ) (hn : ∀ i, 0 < n i)
    (φ : Module.Dual k M) :
    Polynomial.aeval (0 : k) (polynomialCoordinates v₀ v n (SymmetricAlgebra.ι k (Module.Dual k M) φ)) =
      φ v₀ := by
  rw [polynomialCoordinates_ι, map_add, map_sum]
  have hterm (i : I) :
      Polynomial.aeval (0 : k) (Polynomial.X ^ n i * Polynomial.C (φ (v i))) = 0 := by
    rw [map_mul, map_pow, Polynomial.aeval_X, zero_pow (hn i).ne', zero_mul]
  simp only [Polynomial.aeval_C, Algebra.algebraMap_self_apply, hterm, Finset.sum_const_zero,
    add_zero]

private theorem normalized_at_parameter (v₀ : M) (v : I → M) (a : ℤ) (b : I → ℤ)
    (hab : ∀ i, a ≤ b i) (φ : Module.Dual k M)
    (j : Polynomial k →ₐ[k] FractionRing (Polynomial k))
    (t : (FractionRing (Polynomial k))ˣ)
    (htval : (t : FractionRing (Polynomial k)) = j Polynomial.X) :
    algebraMap k (FractionRing (Polynomial k)) (φ v₀) * ↑(t ^ a) +
      ∑ i, algebraMap k (FractionRing (Polynomial k)) (φ (v i)) * ↑(t ^ b i) =
    (↑(t ^ a) : FractionRing (Polynomial k)) *
      j (polynomialCoordinates v₀ v (fun i => (b i - a).toNat)
        (SymmetricAlgebra.ι k (Module.Dual k M) φ)) := by
  have hjC (s : k) : j (Polynomial.C s) = algebraMap k (FractionRing (Polynomial k)) s := by
    simpa only [Polynomial.algebraMap_eq] using j.commutes s
  rw [polynomialCoordinates_ι, map_add, map_sum, mul_add, Finset.mul_sum, hjC]
  congr 1
  · exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [power_normalize t a (b i) (hab i), map_mul, map_pow, hjC, ← htval]
    ac_rfl

variable {H X : Type u} [CommRing H] [HopfAlgebra k H] [Comodule k H M] [CommGroup X]
  [Module.Finite k M]

/-- The counit point of the least component of a strict weighted decomposition
lies in the closure of the projective orbit. -/
theorem counitPoint_mem_closure_of_strictWeightDecomposition
    (π : H →ₐc[k] MonoidAlgebra k X) (σ : X →* Multiplicative ℤ)
    (χ : X) (w : I → X) (m : M) (hm : Module.IsUnimodular k m) (v₀ : M) (v : I → M)
    (hm_eq : m = v₀ + ∑ i, v i)
    (hv₀ : v₀ ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ)
    (hv : ∀ i, v i ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom (w i))
    (hgap : ∀ i, (σ χ).toAdd < (σ (w i)).toAdd)
    (ψ : Module.Dual k M) (hψ : ψ v₀ = 1) (hψv : ∀ i, ψ (v i) = 0) :
    projectiveOrbitMap (H := H) v₀ (Module.isUnimodular_of_apply_eq_one (f := ψ) hψ)
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  let K := FractionRing (Polynomial k)
  let j : Polynomial k →ₐ[k] K := IsScalarTower.toAlgHom k (Polynomial k) K
  have hj : Function.Injective j := IsFractionRing.injective (Polynomial k) K
  have ht : j Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (hj (h.trans j.map_zero.symm))
  let t : Kˣ := Units.mk0 (j Polynomial.X) ht
  let a := (σ χ).toAdd
  let b (i : I) := (σ (w i)).toAdd
  let n (i : I) := (b i - a).toNat
  have hn (i : I) : 0 < n i := by
    have hi : a < b i := hgap i
    dsimp only [n]
    omega
  let F := polynomialCoordinates (k := k) v₀ v n
  have hF : F (SymmetricAlgebra.ι k (Module.Dual k M) ψ) = 1 := by
    simp [F, polynomialCoordinates_ι, hψ, hψv]
  let g := cocharacterPoint π σ t
  let c := t ^ a
  apply counitPoint_mem_closure_of_polynomialCoordinates m hm v₀
    (Module.isUnimodular_of_apply_eq_one (f := ψ) hψ) F ψ hF
    (normalized_at_zero v₀ v n hn) j hj g c
  intro φ
  have hsum : (∑ i, g (matrixCoefficient (C := H) φ (v i))) =
      ∑ i, algebraMap k K (φ (v i)) * (↑(t ^ b i) : K) :=
    Finset.sum_congr rfl fun i _ => cocharacterPoint_matrixCoefficient π σ t (w i) (v i) φ (hv i)
  calc
    g (matrixCoefficient (C := H) φ m) =
        g (matrixCoefficient (C := H) φ v₀) + ∑ i, g (matrixCoefficient (C := H) φ (v i)) := by
      change g (matrixCoefficientLinear (C := H) φ m) = _
      rw [hm_eq]
      simp only [map_add, map_sum, matrixCoefficientLinear_apply]
    _ = algebraMap k K (φ v₀) * (c : K) +
          ∑ i, algebraMap k K (φ (v i)) * (↑(t ^ b i) : K) := by
      rw [hsum, cocharacterPoint_matrixCoefficient π σ t χ v₀ φ hv₀]
    _ = (c : K) * j (F (SymmetricAlgebra.ι k (Module.Dual k M) φ)) :=
      normalized_at_parameter v₀ v a b (fun i => (hgap i).le) φ j t rfl

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CocharacterOrbitSpecialization
