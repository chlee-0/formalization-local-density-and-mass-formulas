import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedResiduePoint

/-! An integral point of the descended twist in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t, S =
latticeTwistDescendedRing the descended ring, smooth over A at a terminal stage hm, and
κ the residue field through the same D.reduction.
* `reductionAlgEquiv`: A ⧸ maximalIdeal A ≃ₐ[A] κ through D.reduction (its kernel is
  (uniformizer) = maximalIdeal A).
* `twistIntegralDescendedPoint_exists`: under hm, hR and Tr(D.reduction τ) = 1, the κ-point φ̄ of
  `twistRationalDescendedPoint_exists` lifts to an A-algebra map φ : S → A with
  (Algebra.ofId A κ) ∘ φ = φ̄. Hence the κ-point of φ, through `latticeTwistFixedPointEquivT`, is
  exactly the integral-model point of the same a ≫ ι. The lift uses only the formal smoothness of S
  and the completeness of A (Mathlib `exists_mkₐ_comp_eq_of_isAdicComplete`).
By `latticeTwistFixedPointEquiv`, φ is a point a_A of the same integral model over B with
σ(a_A)R = a_A. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Reduction
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The kernel of the same reduction is the maximal ideal. -/
theorem reduction_ker_eq_maximalIdeal :
    letI := D.reduction.toAlgebra
    RingHom.ker (Algebra.ofId A κ) = maximalIdeal A := by
  letI := D.reduction.toAlgebra
  have h0 : RingHom.ker D.reduction = maximalIdeal A :=
    D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
  rw [← h0]
  ext x
  exact Iff.rfl

/-- A ⧸ maximalIdeal A ≃ₐ[A] κ through the same reduction. -/
def reductionAlgEquiv :
    letI := D.reduction.toAlgebra
    (A ⧸ maximalIdeal A) ≃ₐ[A] κ := by
  letI := D.reduction.toAlgebra
  exact (Ideal.quotientEquivAlgOfEq A (reduction_ker_eq_maximalIdeal D).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A κ) D.reduction_surjective)

/-- The equivalence composed with the quotient map is the reduction itself. -/
theorem reductionAlgEquiv_mk (x : A) :
    letI := D.reduction.toAlgebra
    reductionAlgEquiv D (Ideal.Quotient.mk (maximalIdeal A) x) = Algebra.ofId A κ x := by
  letI := D.reduction.toAlgebra
  have h := ((reductionAlgEquiv D).toAlgHom.comp (Ideal.Quotient.mkₐ A (maximalIdeal A))).commutes x
  rw [Algebra.ofId_apply]
  simpa using h

end Reduction

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local instance twistIntegralDescendedZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistIntegralDescendedKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistIntegralDescendedKernelRing :
    CommRing ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistIntegralDescendedKernelAlgebra :
    Algebra κ ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistIntegralDescendedKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistIntegralDescendedKernelObjectGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

/-- The κ-point φ̄ of the same descended twist lifts to an A-point φ : S → A over the complete DVR;
its reduction is φ̄, whose point over B ⊗[A] κ is the integral-model point of the same a ≫ ι. -/
theorem twistIntegralDescendedPoint_exists
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    letI : IsScalarTower A κ (TwistRing τ ⊗[A] κ) := twistRightScalarTower τ κ
    ∃ a : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
        (multiHyperbolicSum D L t).identityKernelObject D m,
      (multiHyperbolicSum D L t).identityKernelSchemeLang D m
          (AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
            (residueEmbeddingKappa τ κ) a) =
        (multiHyperbolicSum D L t).identityKernelClosurePoint D m (twistIdentityPoint D L t m hm hR) ∧
      ∃ φ : latticeTwistDescendedRing D L t m τ →ₐ[A] A,
        ((latticeTwistFixedPointEquivT D L t m τ κ).symm ((Algebra.ofId A κ).comp φ)).1 =
          ResidueAffineGroup.pointsMulEquiv (A := A) (k := κ)
            ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
            (a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m) := by
  letI := D.reduction.toAlgebra
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A κ (TwistRing τ ⊗[A] κ) := twistRightScalarTower τ κ
  obtain ⟨a, hLang, φbar, hφbar⟩ := twistRationalDescendedPoint_exists D L t m τ hm hR hτ
  haveI := twistDescendedRing_dilatation_smooth D L t m τ hm
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal A) ((reductionAlgEquiv D).symm.toAlgHom.comp φbar)
  have hred : (Algebra.ofId A κ).comp φ = φbar := by
    apply AlgHom.ext
    intro s
    have h1 := congrArg (fun g : latticeTwistDescendedRing D L t m τ →ₐ[A] A ⧸ maximalIdeal A =>
      reductionAlgEquiv D (g s)) hφ
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
    rw [AlgHom.comp_apply, ← reductionAlgEquiv_mk D]
    exact h1.trans ((reductionAlgEquiv D).apply_symm_apply (φbar s))
  refine ⟨a, hLang, φ, ?_⟩
  rw [hred]
  exact hφbar

end Twist
end LocalDensityMass.BasedLattice
