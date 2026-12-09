import LocalDensityMass.Foundations.LocalFields.MonicResidueEtaleLift
import LocalDensityMass.Geometry.Smoothening.SmoothTestCenterEvaluations

/-! Arbitrary finite residue extensions now have smooth-test lifts in
constructed finite étale integral algebras. Full centre equations vanish
on all such finite-field points. Geometric reduced-fibre detection and arbitrary
nonaffine smooth-test factorization remain separate. -/
noncomputable section
namespace LocalDensityMass.SmoothFiniteResiduePointLifting
open IsLocalRing Polynomial AffineEtaleReduction
open CategoryTheory AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
variable (E : Type u) [Field E] [Algebra (ResidueField A) E]
  [FiniteDimensional (ResidueField A) E] [Algebra A E] [IsScalarTower A (ResidueField A) E]

/-- Each point in every finite residue extension lifts in a CONSTRUCTED finite étale algebra, preserving the entire reduction map and its exact kernel. -/
theorem exists_finite_etale_point_lift (x : S →ₐ[A] E) :
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧ ∃ ρ : AdjoinRoot p →ₐ[A] E,
        Function.Surjective ρ ∧
        RingHom.ker ρ.toRingHom = (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) ∧
        ∃ g : S →ₐ[A] AdjoinRoot p, ρ.comp g = x := by
  obtain ⟨p, hp, hf, he, ρ, hs, hk⟩ :=
    MonicResidueEtaleLift.exists_finite_residue_realization (A := A) E
  letI := hf
  letI := he
  letI : IsAdicComplete (RingHom.ker ρ.toRingHom) (AdjoinRoot p) :=
    hk.symm ▸ FiniteEtaleIdempotents.etaleAdicComplete (A := A) (O := AdjoinRoot p)
  obtain ⟨g, hg⟩ := SmoothEtalePointLifting.exists_reduction_lift ρ hs x
  exact ⟨p, hp, hf, he, ρ, hs, hk, g, hg⟩

variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
  [GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]
  (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance closureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance closureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance residueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

include hk in
/-- The entire full centre ideal is killed by every smooth-test point in every
finite residue extension, with its integral realization constructed internally. -/
theorem integralIdeal_le_finiteFieldPoint_kernel (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S) (x : S →ₐ[A] E) :
    Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  obtain ⟨p, hp, hf, he, ρ, hs, hker⟩ :=
    MonicResidueEtaleLift.exists_finite_residue_realization (A := A) E
  letI := hf
  letI := he
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  let q := Ideal.Quotient.mkₐ A J
  let e : (AdjoinRoot p ⧸ J) ≃ₐ[A] E :=
    by
      change (AdjoinRoot p ⧸ (maximalIdeal A).map (algebraMap A (AdjoinRoot p))) ≃ₐ[A] E
      rw [← hker]
      exact Ideal.quotientKerAlgEquivOfSurjective hs
  let xq : S →ₐ[A] AdjoinRoot p ⧸ J := e.symm.toAlgHom.comp x
  have hi := SmoothTestCenterEvaluations.integralIdeal_le_quotientPoint_kernel
    R k hk π hπ φ xq
  intro r hr
  have h := hi hr
  change e.symm (x (φ r)) = 0 at h
  exact e.symm.injective (h.trans (map_zero e.symm).symm)

end LocalDensityMass.SmoothFiniteResiduePointLifting

namespace LocalDensityMass.DyadicBase
open IsLocalRing
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
/-- The same reduction supplies finiteness of the canonical residue
field. No extra finite-residue or residue-isomorphism certificate is supplied. -/
theorem residueField_finite (D : DyadicBase A κ) : Finite (ResidueField A) := by
  change Finite (A ⧸ maximalIdeal A)
  rw [D.uniformizer_irreducible.maximalIdeal_eq]
  simpa only [CongruenceRing, pow_one] using D.quotient_finite 1
end LocalDensityMass.DyadicBase

namespace LocalDensityMass.BasedLattice
open IsLocalRing Polynomial AffineEtaleReduction
universe u
variable {A F κ S E : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable [Field E] [Algebra (ResidueField A) E] [FiniteDimensional (ResidueField A) E]
  [Algebra A E] [IsScalarTower A (ResidueField A) E]

/-- Terminal points over arbitrary finite residue extensions have integral lifts in finite étale algebras. -/
theorem geometricDilatationStage_finiteResiduePoint_lift
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : (L.geometricDilatationStage D m).carrier →ₐ[A] E) :
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧ ∃ ρ : AdjoinRoot p →ₐ[A] E,
        Function.Surjective ρ ∧
        RingHom.ker ρ.toRingHom = (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) ∧
        ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] AdjoinRoot p, ρ.comp g = x := by
  letI := D.residueField_finite
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact SmoothFiniteResiduePointLifting.exists_finite_etale_point_lift E x

variable [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
/-- Every stage and smooth affine test kills the entire full
centre ideal on every finite residue extension, with lifts constructed. -/
theorem geometricDilatationStage_centerEquations_finiteFieldPoint_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S) (x : S →ₐ[A] E) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Dilatation.integralIdeal (A := A) (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  exact SmoothFiniteResiduePointLifting.integralIdeal_le_finiteFieldPoint_kernel E
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    D.uniformizer D.uniformizer_irreducible φ x

end LocalDensityMass.BasedLattice
