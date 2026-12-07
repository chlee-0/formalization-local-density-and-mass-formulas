import LocalDensityMass.Geometry.Components.OddComponents.TwistLangRational

/-! The residue-group descent point in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t, R the same involution point, R̄ its
κ-residue `twistInvolutionResidue` in the residue group (the special fibre of the same
stage-m smooth model), B = TwistRing τ with Tr(τ̄) = 1 and σ the nontrivial automorphism.
* `twistRationalResiduePoint_exists`: the B ⊗[A] κ-point a of the identity-kernel group from
 `twistRationalLangPoint_exists` gives a' = a ≫ ι in the residue group through the
 same inclusion ι. Then Lang(e_* a) = q_κ̄, σ_*(a') · R̄_B = a' (the descent equation σ(a)R = a modulo the uniformizer) and a' has trivial Pi value.
The proof uses only that ι is a group morphism (`identityKernelInclusion_isMonHom`) and the
inclusion triangle q ≫ ι = R̄ (`twistIdentityPoint_inclusion`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local instance twistResidueDescentZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistResidueDescentKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistResidueDescentKernelRing :
    CommRing ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistResidueDescentKernelAlgebra :
    Algebra κ ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistResidueDescentKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistResidueDescentKernelObjectGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistResidueDescentResidueGroup :
    GrpObj ((multiHyperbolicSum D L t).componentResidueObject D m) :=
  (multiHyperbolicSum D L t).componentResidueGroupObject D m
local instance twistResidueDescentTargetGroup :
    GrpObj ((multiHyperbolicSum D L t).componentTargetObject D m) :=
  (multiHyperbolicSum D L t).componentTargetGroup D m
local instance twistResidueDescentInclusionHom :
    IsMonHom ((multiHyperbolicSum D L t).identityKernelInclusion D m) :=
  (multiHyperbolicSum D L t).identityKernelInclusion_isMonHom D m

/-- The descended B ⊗[A] κ-point of the identity kernel, pushed through the same inclusion into the
residue group, satisfies σ_*(a') · R̄_B = a' with the residue R̄ of the same R. -/
theorem twistRationalResiduePoint_exists
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    ∃ a : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
        (multiHyperbolicSum D L t).identityKernelObject D m,
      (multiHyperbolicSum D L t).identityKernelSchemeLang D m
          (AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
            (residueEmbeddingKappa τ κ) a) =
        (multiHyperbolicSum D L t).identityKernelClosurePoint D m (twistIdentityPoint D L t m hm hR) ∧
      (AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫
          (a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m)) *
        (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫
          twistInvolutionResidue D L t m) =
        a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m ∧
      (a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m) ≫
        (multiHyperbolicSum D L t).identityPi D m = 1 := by
  letI := D.reduction.toAlgebra
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨a, hLang, hdesc⟩ := twistRationalLangPoint_exists D L t m τ hm hR hτ
  set inc := (multiHyperbolicSum D L t).identityKernelInclusion D m with hincdef
  haveI hincHom : IsMonHom inc := twistResidueDescentInclusionHom D L t m
  set q := twistIdentityPoint D L t m hm hR with hqdef
  let a₀ : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).identityKernelObject D m := a
  let s₀ : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).identityKernelObject D m :=
    AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫ a
  let r₀ : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).identityKernelObject D m :=
    AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ q
  have hdesc₀ : s₀ * r₀ = a₀ := hdesc
  have hs : s₀ ≫ inc = AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫ (a₀ ≫ inc) :=
    Category.assoc _ _ _
  have hr : r₀ ≫ inc = AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫
      twistInvolutionResidue D L t m := by
    refine (Category.assoc _ _ _).trans ?_
    rw [hqdef, hincdef, twistIdentityPoint_inclusion D L t m hm hR]
  refine ⟨a₀, hLang, ?_, ?_⟩
  · calc (AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫ (a₀ ≫ inc)) *
          (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫
            twistInvolutionResidue D L t m)
        = (s₀ ≫ inc) * (r₀ ≫ inc) := by rw [hs, hr]
      _ = (s₀ * r₀) ≫ inc := (MonObj.mul_comp s₀ r₀ inc).symm
      _ = a₀ ≫ inc := by rw [hdesc₀]
  · calc (a₀ ≫ inc) ≫ (multiHyperbolicSum D L t).identityPi D m
        = a₀ ≫ (inc ≫ (multiHyperbolicSum D L t).identityPi D m) := Category.assoc _ _ _
      _ = a₀ ≫ (1 : (multiHyperbolicSum D L t).identityKernelObject D m ⟶ _) := by
          rw [hincdef, identityKernelInclusion_identity]
      _ = 1 := MonObj.comp_one a₀

end Twist
end LocalDensityMass.BasedLattice
