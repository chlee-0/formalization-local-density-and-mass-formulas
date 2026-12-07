import LocalDensityMass.Foundations.Smoothness.EtaleReductionFamily
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration

/-! The local direction of the finite étale/unramified residue comparison.
Flatness and integrality derive the local scalar map. No decomposition of a
general finite étale algebra, Henselian classification or model is assumed. -/
noncomputable section
namespace LocalDensityMass.LocalEtaleResidue
open IsLocalRing
universe u

/-- Krull separation gives a finite order and unit factor when the maximal
ideal is principal, even before domainhood has been established. -/
theorem exists_pow_mul_unit_of_principal_maximalIdeal {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : R)
    (hm : maximalIdeal R = Ideal.span ({p} : Set R)) {x : R} (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ a : R, IsUnit a ∧ x = p ^ k * a := by
  classical
  have hs : ∃ k : ℕ, ¬p ^ k ∣ x := by
    by_contra! h
    apply hx
    have hi : x ∈ ⨅ k : ℕ, maximalIdeal R ^ k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact h k
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at hi
  have hn0 : Nat.find hs ≠ 0 := by
    intro he
    have hn := Nat.find_spec hs
    rw [he, pow_zero] at hn
    exact hn (one_dvd x)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hd : p ^ k ∣ x := by
    by_contra h
    exact Nat.find_min hs (by rw [hk]; exact Nat.lt_succ_self k) h
  obtain ⟨a, ha⟩ := hd
  refine ⟨k, a, ?_, ha⟩
  by_contra hu
  have hmA : a ∈ maximalIdeal R := hu
  rw [hm, Ideal.mem_span_singleton] at hmA
  obtain ⟨b, hb⟩ := hmA
  apply Nat.find_spec hs
  rw [hk]
  exact ⟨b, by rw [ha, hb, pow_succ, mul_assoc]⟩

/-- A regular generator of a principal maximal ideal turns finite-order
factorization into cancellation. No domainhood premise is used. -/
theorem domain_of_regular_principal_maximalIdeal {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : R) (hp : IsRegular p)
    (hm : maximalIdeal R = Ideal.span ({p} : Set R)) : IsDomain R := by
  letI : NoZeroDivisors R := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨k, a, ha, he⟩ := exists_pow_mul_unit_of_principal_maximalIdeal p hm hx
    have hr : IsRegular x := he ▸ (hp.pow k).mul ha.isRegular
    exact Or.inr (hr.left (hxy.trans (mul_zero x).symm))⟩
  exact NoZeroDivisors.to_isDomain R

variable {A O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing O] [Algebra A O] [IsLocalRing O]
variable [Module.Finite A O] [Algebra.Etale A O]

omit [IsDomain A] [IsDiscreteValuationRing A] [IsLocalRing O] [Module.Finite A O] in
/-- Étale flatness derives scalar cancellation; it is not an input certificate. -/
theorem scalarTorsionFree : Module.IsTorsionFree A O :=
  FlatClosure.torsionFree_of_flat A

local instance scalarTorsionFreeInstance : Module.IsTorsionFree A O := scalarTorsionFree

/-- Finiteness gives integrality, and flatness makes the scalar map injective. -/
theorem scalarLocalHom : IsLocalHom (algebraMap A O) := inferInstance

local instance scalarLocalHomInstance : IsLocalHom (algebraMap A O) := scalarLocalHom

/-- A local finite étale algebra has exactly the extended base maximal ideal. -/
theorem maximalIdeal_eq (π : A) (hπ : maximalIdeal A = Ideal.span ({π} : Set A)) :
    maximalIdeal O = Ideal.span ({algebraMap A O π} : Set O) := by
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := A), hπ,
    Ideal.map_span, Set.image_singleton]

/-- The residue extension is finite. -/
theorem residueFinite : Module.Finite (ResidueField A) (ResidueField O) := inferInstance

/-- The residue extension is separable. -/
theorem residueSeparable : Algebra.IsSeparable (ResidueField A) (ResidueField O) :=
  inferInstance

include A in
/-- Scalar flatness makes the mapped base uniformizer regular. Together with
the principal maximal ideal and Krull separation this derives domainhood. -/
theorem localDomain : IsDomain O := by
  letI : Algebra.FiniteType A O := Module.Finite.finiteType O
  letI : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing A O
  letI : Module.Flat A O := Algebra.Smooth.flat A O
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hs : IsSMulRegular O π :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hπ.ne_zero)
  have hl : IsLeftRegular (algebraMap A O π) := by
    simpa only [IsSMulRegular, IsLeftRegular, Algebra.smul_def] using hs
  exact domain_of_regular_principal_maximalIdeal (algebraMap A O π)
    ⟨hl, hl.right_of_commute (fun _ => Commute.all _ _)⟩
    (maximalIdeal_eq π hπ.maximalIdeal_eq)

/-- For the local-domain branch, the DVR structure is derived from finite
étaleness. Domainhood is explicit; no decomposition theorem is concealed. -/
theorem localDVR_of_domain [IsDomain O] (π : A) (hπ0 : π ≠ 0)
    (hπ : maximalIdeal A = Ideal.span ({π} : Set A)) : IsDiscreteValuationRing O := by
  letI : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing A O
  have hp0 : algebraMap A O π ≠ 0 := by
    exact fun h => hπ0 ((FaithfulSMul.algebraMap_injective A O) (h.trans (map_zero _).symm))
  have hn : ¬IsField O := by
    intro hf
    have hp : algebraMap A O π ∈ maximalIdeal O := by
      rw [maximalIdeal_eq π hπ]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.mem_bot] at hp
    exact hp0 hp
  apply ((IsDiscreteValuationRing.TFAE O hn).out 1 5).mpr
  exact ⟨⟨algebraMap A O π, maximalIdeal_eq π hπ⟩⟩

/-- The base uniformizer remains an uniformizer in the local-domain
branch, so its relative ramification index is one. -/
theorem uniformizer_irreducible [IsDomain O] (π : A) (hπ0 : π ≠ 0)
    (hπ : maximalIdeal A = Ideal.span ({π} : Set A)) :
    Irreducible (algebraMap A O π) := by
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
  · exact fun h => hπ0 ((FaithfulSMul.algebraMap_injective A O) (h.trans (map_zero _).symm))
  · exact maximalIdeal_eq π hπ

include A in
/-- Every local finite étale algebra over the DVR is itself a DVR;
the former domain premise is now derived internally. -/
theorem localDVR : letI : IsDomain O := localDomain (A := A); IsDiscreteValuationRing O := by
  letI : IsDomain O := localDomain (A := A)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  exact localDVR_of_domain π hπ.ne_zero hπ.maximalIdeal_eq

/-- The mapped base uniformizer is irreducible without a target-domain input. -/
theorem localUniformizer_irreducible (π : A) (hπ0 : π ≠ 0)
    (hπ : maximalIdeal A = Ideal.span ({π} : Set A)) :
    Irreducible (algebraMap A O π) := by
  letI : IsDomain O := localDomain (A := A)
  exact uniformizer_irreducible π hπ0 hπ

/-- The old closure point representation recovers h matrices. -/
def matrixPointsEquiv {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] :
    NaiveOrthogonal.FlatGroup.Point H F O ≃* NaiveOrthogonal.Point H O :=
  NaiveOrthogonal.FlatGroup.Point.naiveEquiv H F

omit [IsLocalRing O] in
/-- H matrix points over a local finite étale algebra give
members of the already constructed full algebra family. -/
theorem matrix_reduction_mem {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    {K : Type u} [Field K] [Algebra A K] (ρ : O →ₐ[A] K)
    (x : NaiveOrthogonal.Point H O) :
    NaiveOrthogonal.FlatGroup.Point.map H F ρ ((matrixPointsEquiv H F).symm x) ∈
      NaiveOrthogonal.FlatGroup.EtaleReduction.subgroup H F K := by
  apply NaiveOrthogonal.FlatGroup.EtaleReduction.specified_subgroup_le H F ρ
  exact ⟨(matrixPointsEquiv H F).symm x, rfl⟩

variable {K : Type u} [Field K] [Algebra A K]
variable (π : A) (hπ : maximalIdeal A = Ideal.span ({π} : Set A))
variable (hπK : algebraMap A K π = 0) (ρ : O →ₐ[A] K)
include hπ hπK

/-- Any such field evaluation has the exact uniformizer kernel. -/
theorem reduction_kernel : RingHom.ker ρ.toRingHom =
    Ideal.span ({algebraMap A O π} : Set O) := by
  have hm : maximalIdeal O ≤ RingHom.ker ρ.toRingHom := by
    rw [maximalIdeal_eq π hπ, Ideal.span_le, Set.singleton_subset_iff]
    change ρ (algebraMap A O π) = 0
    exact (ρ.commutes π).trans hπK
  have hk : RingHom.ker ρ.toRingHom ≠ ⊤ := RingHom.ker_ne_top _
  exact ((maximalIdeal.isMaximal O).eq_of_le hk hm).symm.trans (maximalIdeal_eq π hπ)

/-- Locality of the field evaluation follows from its derived maximal kernel. -/
theorem reductionLocalHom : IsLocalHom ρ.toRingHom where
  map_nonunit x hx := by
    by_contra hn
    have hx0 : ρ x = 0 := by
      change x ∈ RingHom.ker ρ.toRingHom
      rw [reduction_kernel π hπ hπK ρ, ← maximalIdeal_eq π hπ]
      exact hn
    exact (isUnit_iff_ne_zero.mp hx) hx0

/-- The field evaluation factors through the residue field, without
assuming it is surjective onto the ambient field. -/
def residueEmbedding : ResidueField O →+* K := by
  letI := reductionLocalHom π hπ hπK ρ
  exact ResidueField.lift ρ.toRingHom

@[simp] theorem residueEmbedding_residue (x : O) :
    residueEmbedding π hπ hπK ρ (residue O x) = ρ x := rfl

theorem residueEmbedding_injective : Function.Injective (residueEmbedding π hπ hπK ρ) :=
  (residueEmbedding π hπ hπK ρ).injective

theorem residueEmbedding_comp :
    (residueEmbedding π hπ hπK ρ).comp (residue O) = ρ.toRingHom := rfl

/-- The factorization determines the residue embedding uniquely. -/
theorem residueEmbedding_unique (f : ResidueField O →+* K)
    (hf : f.comp (residue O) = ρ.toRingHom) : f = residueEmbedding π hπ hπK ρ := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact RingHom.congr_fun hf x

/-- Derived kernel and cancellation make the specified-center step
preserve h matrix points over the local étale algebra exactly. -/
def dilatationMatrixPointsEquiv {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (hπ0 : π ≠ 0) :
    (NaiveOrthogonal.FlatGroup.LiftableReduction.DilatationRing H F ρ π →ₐ[A] O) ≃
      NaiveOrthogonal.Point H O :=
  (NaiveOrthogonal.FlatGroup.LiftableReduction.integralPointsEquiv H F ρ π hπ0
    (reduction_kernel π hπ hπK ρ)).trans (matrixPointsEquiv H F).toEquiv

end LocalDensityMass.LocalEtaleResidue

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
variable {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Reduction derives every kernel/nonzero-scalar/cancellation
input for the local finite étale point-preserving step over any residue field
extension. No surjectivity onto that ambient extension is required. -/
def localEtaleDilatationMatrixPointsEquiv (K : Type u) [Field K] [Algebra κ K] :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    ∀ ρ : O →ₐ[A] K,
      (NaiveOrthogonal.FlatGroup.LiftableReduction.DilatationRing L.gram F ρ D.uniformizer →ₐ[A] O) ≃
        NaiveOrthogonal.Point L.gram O := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  intro ρ
  have hz : algebraMap A K D.uniformizer = 0 := by
    change algebraMap κ K (D.reduction D.uniformizer) = 0
    have hd : D.reduction D.uniformizer = 0 := by
      change D.uniformizer ∈ RingHom.ker D.reduction
      rw [D.reduction_kernel]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hd, map_zero]
  exact LocalEtaleResidue.dilatationMatrixPointsEquiv D.uniformizer
    D.uniformizer_irreducible.maximalIdeal_eq hz ρ L.gram F D.uniformizer_irreducible.ne_zero

end LocalDensityMass.BasedLattice
