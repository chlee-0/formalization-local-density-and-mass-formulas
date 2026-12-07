import LocalDensityMass.Geometry.Smoothening.SmoothTestCenterFactorization

/-! All smooth affine tests factor uniquely through every finite chain
of full-centre saturated steps. Each successor factor is constructed from the
proved centre divisions; compatibility and uniqueness use the same
coordinate maps. The initial flat closure has its exact affine property; nonaffine gluing and
the first specialized centre remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.FlatClosure
universe u
variable (A : Type u) [CommRing A] [IsDomain A]
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (R : Type u) [CommRing R] [Algebra A R]
variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Smooth affine tests factor uniquely through the initial flat
closure; target torsion-freeness follows from Smooth, not a supplied premise. -/
theorem existsUnique_smoothTest_lift (φ : R →ₐ[A] S) :
    ∃! g : Ring A F R →ₐ[A] S, g.comp (quotientMap A F R) = φ := by
  letI : Module.IsTorsionFree A S := torsionFree_of_flat A
  let e := represented A F R (T := S)
  refine ⟨e.symm φ, e.apply_symm_apply φ, ?_⟩
  intro g hg
  exact e.injective (hg.trans (e.apply_symm_apply φ).symm)

end LocalDensityMass.FlatClosure

namespace LocalDensityMass.AffineEtaleReduction.Chain
open IsLocalRing
universe u
variable {A S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : Irreducible π)
variable (hr : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance closureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance residueScalars : Algebra k (AlgebraicClosure k) :=
  AlgebraicClosure.instAlgebra k
local instance closureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance residueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance closureAlgebraic : Algebra.IsAlgebraic k (AlgebraicClosure k) :=
  AlgebraicClosure.isAlgebraic k
variable (G : GroupAlgebra A)

/-- Saturated step has unique lifting against every smooth affine test. -/
theorem existsUnique_smoothTest_stepLift (φ : G.carrier →ₐ[A] S) :
    ∃! g : (step F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G).carrier →ₐ[A] S,
      g.comp (stepMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G) = φ :=
  SmoothTestCenterFactorization.existsUnique_dilatation_lift G.carrier k hr F π hπ φ

/-- Composed coordinates have the unique affine smooth-test property
at every finite stage, including the zero/empty chain. No stage certificate. -/
theorem existsUnique_smoothTest_chainLift (m : ℕ) (φ : G.carrier →ₐ[A] S) :
    ∃! g : (stage F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m).carrier →ₐ[A] S,
      g.comp (coordinateMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m) = φ := by
  induction m with
  | zero =>
    refine ⟨φ, ?_, ?_⟩
    · exact AlgHom.comp_id φ
    · intro g hg
      exact (AlgHom.comp_id g).symm.trans hg
  | succ m ih =>
    obtain ⟨ψ, hψ, uψ⟩ := ih
    let B := stage F k (AlgebraicClosure k) hk π
      (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m
    obtain ⟨g, hg, ug⟩ := existsUnique_smoothTest_stepLift F k hk π hπ hr B ψ
    refine ⟨g, ?_, ?_⟩
    · change g.comp ((stepMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero B).comp
        (coordinateMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m)) = φ
      rw [← AlgHom.comp_assoc, hg, hψ]
    · intro g' hg'
      apply ug
      apply uψ
      let t : (step F k (AlgebraicClosure k) hk π
          (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero B).carrier →ₐ[A] S := g'
      have ht : t.comp ((stepMap F k (AlgebraicClosure k) hk π
          (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero B).comp
          (coordinateMap F k (AlgebraicClosure k) hk π
          (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m)) = φ := hg'
      exact (AlgHom.comp_assoc t _ _).trans ht

end LocalDensityMass.AffineEtaleReduction.Chain

namespace LocalDensityMass.BasedLattice
open IsLocalRing AffineEtaleReduction
open scoped TensorProduct
universe u
variable {A F κ S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Every stage has entire scheme-theoretic smooth affine-test
centre containment over its canonical residue field/base A. -/
theorem geometricDilatationStage_centerEquation_specialFiber_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ r ∈ Dilatation.integralIdeal (A := A) (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ),
      (1 ⊗ₜ[A] φ r : ResidueField A ⊗[A] S) = 0 := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  intro r hr
  exact SmoothTestCenterFactorization.integralEquation_specialFiber_zero
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    D.uniformizer D.uniformizer_irreducible φ hr

/-- Every group has unique smooth affine-test factorization through
its same retained full-centre saturated successor construction. -/
theorem geometricDilatationStage_existsUnique_smoothTest_stepLift
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃! g : Dilatation.Ring (A := A) (L.geometricDilatationStage D m).carrier
        F κ (AlgebraicClosure κ) D.uniformizer →ₐ[A] S,
      g.comp (AffineDilatation.comparison A F (L.geometricDilatationStage D m).carrier
        D.uniformizer (Dilatation.generators (A := A)
          (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ))) = φ := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  exact SmoothTestCenterFactorization.existsUnique_dilatation_lift
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    F D.uniformizer D.uniformizer_irreducible φ

/-- Every stage receives unique smooth affine-test factors from the same
stage-zero source by its composed chain coordinate map. -/
theorem geometricDilatationStage_existsUnique_smoothTest_chainLift
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D 0).carrier →ₐ[A] S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃! g : (L.geometricDilatationStage D m).carrier →ₐ[A] S,
      g.comp (Chain.coordinateMap F κ (AlgebraicClosure κ)
        D.reduction_surjective D.uniformizer D.reduction_kernel
        D.uniformizer_irreducible.ne_zero (L.geometricDilatationStage D 0) m) = φ := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Chain.existsUnique_smoothTest_chainLift F κ D.reduction_surjective
    D.uniformizer D.uniformizer_irreducible
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    (L.geometricDilatationStage D 0) m φ

end LocalDensityMass.BasedLattice
