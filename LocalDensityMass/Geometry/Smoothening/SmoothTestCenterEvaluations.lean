import LocalDensityMass.Geometry.Smoothening.SmoothEtalePointLifting
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness

/-! Full centre equations on smooth-test residue points.
The integral lift is constructed in the same finite étale algebra. This proves
all such evaluations, not that arbitrary residue extensions are realized by
finite étale algebras or that the whole special fibre factors through the centre. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.SmoothTestCenterEvaluations
open IsLocalRing AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]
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
variable {S O : Type u} [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

omit [Algebra.FiniteType A R] in
include hk in
/-- Every smooth-test point over a finite étale residue field annihilates
every integral equation of the same full geometric centre. -/
theorem integralIdeal_residuePoint_zero (φ : R →ₐ[A] S)
    (x : S →ₐ[A] ResidueField O) {r : R}
    (hr : r ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)) :
    x (φ r) = 0 := by
  obtain ⟨g, hg⟩ := SmoothEtalePointLifting.exists_residue_lift x
  letI := LocalEtaleResidue.scalarLocalHom (A := A) (O := O)
  letI := LocalEtaleResidue.closureResidueAlgebra hk
  let τ := LocalEtaleResidue.closureResidueEmbedding (O := O) hk
  let ρ : O →ₐ[A] AlgebraicClosure k := LocalEtaleResidue.closureReduction (O := O) hk
  have hz := Dilatation.integral_equation_zero (A := A) R k (AlgebraicClosure k)
    ρ (affineMap (g.comp φ)) hr
  rw [coordinates_affineMap] at hz
  change τ (residue O (g (φ r))) = 0 at hz
  apply τ.injective
  have hx := AlgHom.congr_fun hg (φ r)
  change residue O (g (φ r)) = x (φ r) at hx
  change τ (x (φ r)) = τ 0
  rw [← hx, hz, map_zero]

omit [Algebra.FiniteType A R] in
include hk in
/-- Entire ideal containment in the kernel of each residue point;
no finite list of equations or selected rows replaces the full centre. -/
theorem integralIdeal_le_residuePoint_kernel (φ : R →ₐ[A] S)
    (x : S →ₐ[A] ResidueField O) :
    Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  intro r hr
  exact integralIdeal_residuePoint_zero R k hk φ x hr

omit [IsLocalRing O] in
include hk in
/-- The entire full centre ideal vanishes on every smooth-test point of the
mapped-maximal quotient of ANY finite étale algebra, including zero/products. -/
theorem integralIdeal_le_quotientPoint_kernel (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S)
    (x : S →ₐ[A] O ⧸ (maximalIdeal A).map (algebraMap A O)) :
    Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  obtain ⟨g, hg⟩ := SmoothEtalePointLifting.exists_quotient_lift x
  let q := Ideal.Quotient.mkₐ A ((maximalIdeal A).map (algebraMap A O))
  have hc := Dilatation.etale_centerCondition (A := A) R k π hπ hk (affineMap (g.comp φ))
  have hi : Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k) ≤
      RingHom.ker (q.comp (g.comp φ)).toRingHom := by
    rw [← Dilatation.generators_span (A := A) R k (AlgebraicClosure k)]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    simp only [coordinates_affineMap] at hc
    exact hc j
  intro r hr
  have h := hi hr
  change q (g (φ r)) = 0 at h
  have he := AlgHom.congr_fun hg (φ r)
  change q (g (φ r)) = x (φ r) at he
  exact he.symm.trans h

end LocalDensityMass.SmoothTestCenterEvaluations

namespace LocalDensityMass.BasedLattice
open IsLocalRing AffineEtaleReduction
universe u
variable {A F κ O S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

/-- Every point of the zero-defect residue group lifts into the
same local finite étale algebra, with entire reduction equality. -/
theorem geometricDilatationStage_residuePoint_lift (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0)
    (x : (L.geometricDilatationStage D m).carrier →ₐ[A] ResidueField O) :
    ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] O,
      (SmoothEtalePointLifting.residueMap (A := A) (O := O)).comp g = x := by
  letI := L.geometricDilatationStage_smooth_of_defect_zero D m hz
  exact SmoothEtalePointLifting.exists_residue_lift x

/-- Numerical termination now gives integral point lifts at every
terminal stage, retaining every residue coordinate. -/
theorem geometricDilatationStage_residuePoint_lift_of_initial_le (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : (L.geometricDilatationStage D m).carrier →ₐ[A] ResidueField O) :
    ∃ g : (L.geometricDilatationStage D m).carrier →ₐ[A] O,
      (SmoothEtalePointLifting.residueMap (A := A) (O := O)).comp g = x :=
  L.geometricDilatationStage_residuePoint_lift D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm) x

variable [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]

/-- Every stage, not just terminal stages, has zero full-centre equations
on all residue points of smooth affine tests in finite étale DVRs. -/
theorem geometricDilatationStage_centerEquations_residuePoint_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S)
    (x : S →ₐ[A] ResidueField O) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Dilatation.integralIdeal (A := A) (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact SmoothTestCenterEvaluations.integralIdeal_le_residuePoint_kernel
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) φ x

omit [IsLocalRing O] in
/-- Whole mapped-maximal finite étale quotient tests retain every centre
equation. No locality/nonzero assumption on the integral target is supplied. -/
theorem geometricDilatationStage_centerEquations_quotientPoint_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S)
    (x : S →ₐ[A] O ⧸ (maximalIdeal A).map (algebraMap A O)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Dilatation.integralIdeal (A := A) (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ) ≤
      RingHom.ker (x.comp φ).toRingHom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact SmoothTestCenterEvaluations.integralIdeal_le_quotientPoint_kernel
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    D.uniformizer D.uniformizer_irreducible φ x

end LocalDensityMass.BasedLattice
