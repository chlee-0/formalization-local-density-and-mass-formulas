import LocalDensityMass.Foundations.GroupCentres.FullCenterIntegralPoints
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleDecomposition
import Mathlib.Algebra.Divisibility.Prod

/-! Whole finite étale point preservation for the same full geometric-center
step. Local product coordinates assemble divisions, including empty
products. No field reduction of a nonlocal algebra is assigned kernel πO. -/
noncomputable section
namespace LocalDensityMass.AffineDilatation

/-- Literal product coordinates detect scalar divisibility, also for empty products. -/
theorem scalar_dvd_iff_pi {A O : Type*} [CommRing A] [CommRing O] [Algebra A O]
    {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra A (T i)]
    (e : O ≃ₐ[A] ∀ i, T i) (π : A) (x : O) :
    algebraMap A O π ∣ x ↔ ∀ i, algebraMap A (T i) π ∣ e x i := by
  rw [← map_dvd_iff e, pi_dvd_iff, e.commutes]
  rfl

end LocalDensityMass.AffineDilatation

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
open IsLocalRing
universe u
variable {A O k : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]
  [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
  [Field k] [Algebra A k]
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
local instance etalePointAmbientAlgebra : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance etalePointAmbientAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance etalePointResidueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance etalePointAmbientTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
local instance etaleCoordinateCommRing : CommRing (CoordinateRing H F) := Ideal.Quotient.commRing _

omit [IsFractionRing A F] in
/-- Local factors and their derived residue embeddings supply all divided
coordinates over any finite étale target, without a locality/nonzero premise. -/
theorem etale_centerCondition (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) (x : Point H F O) :
    AffineDilatation.CenterCondition A (CoordinateRing H F) π
      (generators H F k (AlgebraicClosure k)) x.coordinates := by
  have hz : algebraMap A (AlgebraicClosure k) π = 0 := by
    have h : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hk, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (AlgebraicClosure k) (algebraMap A k π) = 0
    rw [h, map_zero]
  intro j
  apply (AffineDilatation.scalar_dvd_iff_pi (FiniteEtaleDecomposition.localProduct (A := A) (O := O)) π _).mpr
  intro i
  letI := (FiniteEtaleDecomposition.component_finiteEtale i).1
  letI := (FiniteEtaleDecomposition.component_finiteEtale i).2
  letI := FiniteEtaleDecomposition.component_local i
  let ρ := LocalEtaleResidue.closureReduction (O := FiniteEtaleDecomposition.Component i) hk
  have hr := LocalEtaleResidue.reduction_kernel π hπ.maximalIdeal_eq hz ρ
  have h := integral_centerCondition H F k (AlgebraicClosure k) π ρ hr
    (Point.map H F (Ideal.Quotient.mkₐ A _) x)
  exact h j

/-- The same saturated step preserves all closure points of every finite étale algebra. -/
def etaleClosurePointsEquiv (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    (Ring H F k (AlgebraicClosure k) π →ₐ[A] O) ≃ Point H F O := by
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  exact {
    toFun := fun f => ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k (AlgebraicClosure k)))⟩
    invFun := fun x => AffineDilatation.lift A F _ π (generators H F k (AlgebraicClosure k)) x.coordinates
      (etale_centerCondition H F π hπ hk x)
    left_inv := fun f => AffineDilatation.hom_ext A F _ π _ hπ.ne_zero _ f
      (AffineDilatation.lift_comparison A F _ π _ _ _)
    right_inv := fun x => Point.ext H F (AffineDilatation.lift_comparison A F _ π _ x.coordinates _) }

/-- Whole h matrix points are preserved, including zero/nonlocal finite étale algebras. -/
def etaleIntegralPointsEquiv (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    (Ring H F k (AlgebraicClosure k) π →ₐ[A] O) ≃ NaiveOrthogonal.Point H O := by
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  exact (etaleClosurePointsEquiv H F π hπ hk).trans (Point.naiveEquiv H F).toEquiv

/-- The whole finite étale bijection is the literal closure comparison. -/
theorem etaleIntegralPointsEquiv_apply (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (f : Ring H F k (AlgebraicClosure k) π →ₐ[A] O) :
    etaleIntegralPointsEquiv H F π hπ hk f =
      Point.naive H F ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k (AlgebraicClosure k)))⟩ := rfl

/-- Product assembly agrees with the local equivalence and unique inverse. -/
theorem etaleIntegralPointsEquiv_eq_local [IsLocalRing O]
    (π : A) (hπ : Irreducible π) (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    etaleIntegralPointsEquiv H F π hπ hk = localIntegralPointsEquiv (O := O) H F π hπ hk := by
  apply Equiv.ext
  intro f
  rfl

/-- Whole finite étale point preservation is natural along every target algebra map. -/
theorem etaleIntegralPointsEquiv_natural {U : Type u} [CommRing U] [Algebra A U]
    [Module.Finite A U] [Algebra.Etale A U]
    (π : A) (hπ : Irreducible π) (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (φ : O →ₐ[A] U) (f : Ring H F k (AlgebraicClosure k) π →ₐ[A] O) :
    etaleIntegralPointsEquiv H F π hπ hk (φ.comp f) =
      NaiveOrthogonal.Point.mapHom H φ (etaleIntegralPointsEquiv H F π hπ hk f) := by
  rw [etaleIntegralPointsEquiv_apply, etaleIntegralPointsEquiv_apply]
  let x : Point H F O := ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k (AlgebraicClosure k)))⟩
  change (Point.map H F φ x).naive H F = _
  exact Point.naive_map H F φ x

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.UnramifiedField
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
variable {O : Type u} [CommRing O] [Algebra (FiniteExtension.Integers F) O]
  [Module.Finite (FiniteExtension.Integers F) O] [Algebra.Etale (FiniteExtension.Integers F) O]
local instance etaleIntegerBaseDVR : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
local instance etaleIntegerComplete : IsAdicComplete (maximalIdeal (FiniteExtension.Integers F)) (FiniteExtension.Integers F) := FiniteExtension.integer_isAdicComplete F
local instance etaleIntegerFractionRing : IsFractionRing (FiniteExtension.Integers F) F := FiniteExtension.integer_fractionRing F
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) (FiniteExtension.Integers F))

/-- Finite dyadic data give whole point preservation for every
finite étale integer algebra, including nonlocal and zero algebras. -/
def fullCenterEtaleIntegerPointsEquiv (π : FiniteExtension.Integers F) (hπ : Irreducible π) :
    let k := FiniteExtension.Residue F
    letI : Algebra (FiniteExtension.Integers F) (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (residue (FiniteExtension.Integers F))).toAlgebra
    letI : SMul (FiniteExtension.Integers F) (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower (FiniteExtension.Integers F) k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := FiniteExtension.Integers F) (S := k)
        (A := AlgebraicClosure k) (fun _ => rfl)
    (FullDilatation.Ring H F k (AlgebraicClosure k) π →ₐ[FiniteExtension.Integers F] O) ≃
      NaiveOrthogonal.Point H O :=
  FullDilatation.etaleIntegralPointsEquiv H F π hπ ker_residue

end LocalDensityMass.UnramifiedField

namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable {n : ℕ}

/-- Reduction and base completeness preserve whole points of every
finite étale target at the same geometric-contraction subgroup step. -/
def geometricFullCenterEtalePointsEquiv (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer →ₐ[A] O) ≃
      NaiveOrthogonal.Point L.gram O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact FullDilatation.etaleIntegralPointsEquiv L.gram F D.uniformizer
    D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)

end LocalDensityMass.BasedLattice
