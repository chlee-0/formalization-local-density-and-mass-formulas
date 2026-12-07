import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueDescentPoint
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedPoints
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ResidueAffineGroupCoordinates

/-! The κ-point of the descended twist in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t, O the coordinate ring of the same
stage-m integral model, R its same integral involution lift, R̄ the κ-residue of R, B = TwistRing τ
with Tr(τ̄) = 1, and S = latticeTwistDescendedRing the descended ring.
* `residuePointsMulEquiv_comp`: the residue point equivalence
  (`ResidueAffineGroup.pointsMulEquiv`, residue-group points over a k-algebra T ≃* points of the
  integral model over T) is natural in k-algebra maps T → U.
* `twistRight_algebraMap`, `twistRightScalarTower`: on B ⊗[A] κ the default A-structure is the
  composite A → κ → B ⊗[A] κ through the right κ-structure.
* `twistRationalDescendedPoint_exists`: under hm, hR and Tr(D.reduction τ) = 1, the B ⊗[A] κ-point
  a of the identity kernel from `twistRationalResiduePoint_exists` (Lang(e_* a) = q_κ̄) gives an
  A-algebra map φ̄ : S → κ whose point over B ⊗[A] κ (`latticeTwistFixedPointEquivT`) is exactly the
  integral-model point of a ≫ ι. The proof transports σ_*(a ≫ ι) · R̄_B = a ≫ ι through the
  multiplicative equivalence and identifies the image of R̄ with the reduction of the same R. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Natural
variable {A k : Type u} [CommRing A] [Field k] [Algebra A k]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (AffineEtaleReduction.affine (A := A) R)]
variable {T U : Type u} [CommRing T] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
  [CommRing U] [Algebra A U] [Algebra k U] [IsScalarTower A k U]

/-- The residue point equivalence is natural in residue-algebra maps. -/
theorem residuePointsMulEquiv_comp (f : T →ₐ[k] U)
    (p : AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) :
    ResidueAffineGroup.pointsMulEquiv (A := A) (k := k) R (AffineEtaleReduction.affineMap f ≫ p) =
      AffineEtaleReduction.affineMap (f.restrictScalars A) ≫
        ResidueAffineGroup.pointsMulEquiv (A := A) (k := k) R p := by
  apply (AffineEtaleReduction.coordinatesEquiv (A := A) R).injective
  apply AlgHom.ext
  intro r
  change AffineEtaleReduction.coordinates R
      (ResidueAffineGroup.pointsMulEquiv (A := A) (k := k) R (AffineEtaleReduction.affineMap f ≫ p)) r =
    AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap (f.restrictScalars A) ≫
      ResidueAffineGroup.pointsMulEquiv (A := A) (k := k) R p) r
  simp only [ResidueAffineGroup.pointsMulEquiv_carrier, AffineEtaleReduction.coordinates_comp,
    AlgHom.comp_apply, AlgHom.restrictScalars_apply]

end Natural

section Tower
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (τ : A)
  (κ : Type u) [Field κ] [Algebra A κ]

/-- The default A-structure on B ⊗[A] κ is the right κ-structure after A → κ. -/
theorem twistRight_algebraMap (x : A) :
    (1 : TwistRing τ) ⊗ₜ[A] algebraMap A κ x = algebraMap A (TwistRing τ ⊗[A] κ) x := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := TwistRing τ),
    TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

/-- The scalar tower A → κ → B ⊗[A] κ for the right κ-structure. -/
theorem twistRightScalarTower :
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    IsScalarTower A κ (TwistRing τ ⊗[A] κ) := by
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun x => (twistRight_algebraMap τ κ x).symm)

end Tower

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local instance twistDescendedResidueZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistDescendedResidueKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistDescendedResidueKernelRing :
    CommRing ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistDescendedResidueKernelAlgebra :
    Algebra κ ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistDescendedResidueKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistDescendedResidueKernelObjectGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistDescendedResidueResidueGroup :
    GrpObj ((multiHyperbolicSum D L t).componentResidueObject D m) :=
  (multiHyperbolicSum D L t).componentResidueGroupObject D m
local instance twistDescendedResidueTargetGroup :
    GrpObj ((multiHyperbolicSum D L t).componentTargetObject D m) :=
  (multiHyperbolicSum D L t).componentTargetGroup D m
local instance twistDescendedResidueInclusionHom :
    IsMonHom ((multiHyperbolicSum D L t).identityKernelInclusion D m) :=
  (multiHyperbolicSum D L t).identityKernelInclusion_isMonHom D m

/-- The κ-point φ̄ : S → κ of the same descended twist determined by the descended
identity-kernel point a: its point over B ⊗[A] κ is exactly the integral-model point of a ≫ ι. -/
theorem twistRationalDescendedPoint_exists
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
      ∃ φ : latticeTwistDescendedRing D L t m τ →ₐ[A] κ,
        ((latticeTwistFixedPointEquivT D L t m τ κ).symm φ).1 =
          ResidueAffineGroup.pointsMulEquiv (A := A) (k := κ)
            ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
            (a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m) := by
  letI := D.reduction.toAlgebra
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A κ (TwistRing τ ⊗[A] κ) := twistRightScalarTower τ κ
  obtain ⟨a, hLang, hdesc, -⟩ := twistRationalResiduePoint_exists D L t m τ hm hR hτ
  let Φ := ResidueAffineGroup.pointsMulEquiv (A := A) (k := κ) (T := TwistRing τ ⊗[A] κ)
    ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
  let a' : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).componentResidueObject D m :=
    a ≫ (multiHyperbolicSum D L t).identityKernelInclusion D m
  let x : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).componentResidueObject D m :=
    AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫ a'
  let y : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      (multiHyperbolicSum D L t).componentResidueObject D m :=
    AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ twistInvolutionResidue D L t m
  have hσ : (twistSigmaKappa τ κ).restrictScalars A = twistSigmaT τ κ := AlgHom.ext fun _ => rfl
  have h1 : Φ x = AffineEtaleReduction.affineMap (twistSigmaT τ κ) ≫ Φ a' :=
    (residuePointsMulEquiv_comp ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
      (twistSigmaKappa τ κ) a').trans (by rw [hσ])
  have hRbar : twistInvolutionResidue D L t m =
      AffineEtaleReduction.affineMap ((multiHyperbolicSum D L t).smoothResidueEvaluation D m
        (Algebra.ofId A κ) (twistInvolutionNaivePoint D L t)) :=
    (twistInvolutionResidue_eq_pointHom D L t m).trans
      ((multiHyperbolicSum D L t).smoothResiduePointHom_coordinates D A m
        (Algebra.ofId A κ) (twistInvolutionNaivePoint D L t))
  have h2 : Φ y = AffineEtaleReduction.affineMap (Algebra.ofId A (TwistRing τ ⊗[A] κ)) ≫
      twistInvolutionIntegralLift D L t m := by
    apply (AffineEtaleReduction.coordinatesEquiv (A := A)
      ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier).injective
    apply AlgHom.ext
    intro r
    have hc := AlgHom.congr_fun (ResidueAffineGroup.pointsMulEquiv_carrier (A := A) (k := κ)
      (T := TwistRing τ ⊗[A] κ) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
      (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫
        twistInvolutionResidue D L t m)) r
    have hy := AlgHom.congr_fun (AffineEtaleReduction.coordinates_comp (A := κ)
      (κ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
      (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) (twistInvolutionResidue D L t m))
      (Algebra.TensorProduct.includeRight r)
    have hRc : AffineEtaleReduction.coordinates (A := κ)
        (κ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
        (twistInvolutionResidue D L t m) (Algebra.TensorProduct.includeRight r) =
          D.reduction ((multiHyperbolicSum D L t).isometryAlgebraMap D m A
            (twistInvolutionNaivePoint D L t) r) := by
      simp only [hRbar, AffineEtaleReduction.coordinates_affineMap,
        Algebra.TensorProduct.includeRight_apply, smoothResidueEvaluation_tmul, map_one, one_mul]
      try rfl
    have hz' : AffineEtaleReduction.coordinates (A := A)
        ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
        (twistInvolutionIntegralLift D L t m) r =
          (multiHyperbolicSum D L t).isometryAlgebraMap D m A (twistInvolutionNaivePoint D L t) r := by
      rw [twistInvolutionIntegralLift_coordinates, AffineEtaleReduction.coordinates_affineMap]
    have hz := AlgHom.congr_fun (AffineEtaleReduction.coordinates_comp (A := A)
      ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
      (Algebra.ofId A (TwistRing τ ⊗[A] κ)) (twistInvolutionIntegralLift D L t m)) r
    calc _ = AffineEtaleReduction.coordinates (A := κ)
          (κ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
          (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫
            twistInvolutionResidue D L t m) (Algebra.TensorProduct.includeRight r) := hc
      _ = Algebra.ofId κ (TwistRing τ ⊗[A] κ) (AffineEtaleReduction.coordinates (A := κ)
          (κ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
          (twistInvolutionResidue D L t m) (Algebra.TensorProduct.includeRight r)) := hy
      _ = Algebra.ofId κ (TwistRing τ ⊗[A] κ) (D.reduction
          ((multiHyperbolicSum D L t).isometryAlgebraMap D m A (twistInvolutionNaivePoint D L t) r)) := by
          rw [hRc]
      _ = algebraMap A (TwistRing τ ⊗[A] κ)
          ((multiHyperbolicSum D L t).isometryAlgebraMap D m A (twistInvolutionNaivePoint D L t) r) :=
          twistRight_algebraMap τ κ _
      _ = Algebra.ofId A (TwistRing τ ⊗[A] κ) (AffineEtaleReduction.coordinates (A := A)
          ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
          (twistInvolutionIntegralLift D L t m) r) := by rw [hz', Algebra.ofId_apply]
      _ = _ := hz.symm
  have hfix : twistPointActionT _ (twistInvolutionIntegralLift D L t m) τ κ (Φ a') = Φ a' := by
    change (AffineEtaleReduction.affineMap (twistSigmaT τ κ) ≫ Φ a') *
        (AffineEtaleReduction.affineMap (Algebra.ofId A (TwistRing τ ⊗[A] κ)) ≫
          twistInvolutionIntegralLift D L t m) = Φ a'
    rw [← h1, ← h2]
    exact (map_mul Φ x y).symm.trans (congrArg Φ hdesc)
  refine ⟨a, hLang, latticeTwistFixedPointEquivT D L t m τ κ ⟨Φ a', hfix⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  try rfl

end Twist
end LocalDensityMass.BasedLattice
