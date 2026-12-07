import LocalDensityMass.Foundations.FlatDescent.ResidueTensorUniversal
import LocalDensityMass.Foundations.Representations.TerminalScalarAction

/-! The same quotient action on every receiving residue algebra,using
its universal tensor comparison and both projection equations.
Whole residual Q descends from the normalized norm isometry. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance terminalResidueActionModule : Module κ (L.Residual D i) := L.residualModule D i
local instance terminalResidueActionTower :
    letI : Algebra A κ := D.reduction.toAlgebra
    IsScalarTower A κ (L.Residual D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.residualModule_tower D i
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- Quotient projection with every receiving residue coefficient. -/
def terminalResidueProjection :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[A] L.normLattice D.uniformizer i →ₗ[T] T ⊗[κ] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.terminalResidueScalarComparison D i).symm.toLinearMap.comp
    (L.tensorResidualProjection D i)

/-- No coefficient or quotient representative is changed by the projection. -/
theorem terminalResidueProjection_tmul (t : T) (x : L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueProjection D i (t ⊗ₜ[A] x) = t ⊗ₜ[κ] Submodule.Quotient.mk x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change (L.terminalResidueScalarComparison D i).symm (t ⊗ₜ[A] Submodule.Quotient.mk x) = _
  exact (L.terminalResidueScalarComparison_tmul D i t (Submodule.Quotient.mk x)).2

/-- Every residue tensor has a preimage under the whole projection. -/
theorem terminalResidueProjection_surjective :
    letI : Algebra A κ := D.reduction.toAlgebra
    Function.Surjective (L.terminalResidueProjection D (T := T) i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z t hz ht =>
    obtain ⟨v, rfl⟩ := hz
    obtain ⟨w, rfl⟩ := ht
    exact ⟨v+w, map_add _ _ _⟩
  | tmul t z =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
    exact ⟨t ⊗ₜ[A] x, L.terminalResidueProjection_tmul D i t x⟩

/-- Pullback of the entire residual quadratic polynomial is the same
normalized integral quadratic polynomial. No polar-only replacement or inverse2. -/
theorem terminalResidueProjection_quadratic :
    letI : Algebra A κ := D.reduction.toAlgebra
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).comp
      (L.terminalResidueProjection D i) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply baseChange_ext
  intro x
  change ScalarExtension.quadratic (L.residualQuadratic D i)
    (L.terminalResidueProjection D i (1 ⊗ₜ[A] x)) = _
  rw [L.terminalResidueProjection_tmul, ScalarExtension.quadratic_tmul,
    L.residualQuadratic_mk, L.tensorNormalizedQuadratic_tmul]
  simp only [mul_one]
  exact (IsScalarTower.algebraMap_apply A κ T (L.integralQValue D.uniformizer i x)).symm

variable [IsAdicComplete (maximalIdeal A) A] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
variable [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]

/-- Same terminal quotient operator through the tensor comparison. -/
def terminalResidueTensorEquiv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[κ] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let r := L.terminalResidueScalarComparison D (T := T) i
  exact r ≪≫ₗ L.terminalScalarResidualTensorEquiv D m hm i p ≪≫ₗ r.symm

/-- Both whole projection equations,including inverse operators,
on every receiving tensor vector. No tensor-radical equality is invoked. -/
theorem terminalResidueTensorEquiv_projection
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueTensorEquiv D i m hm p (L.terminalResidueProjection D i w) =
        L.terminalResidueProjection D i (L.terminalScalarNormTensorEquiv D m hm i p w) ∧
      (L.terminalResidueTensorEquiv D i m hm p).symm (L.terminalResidueProjection D i w) =
        L.terminalResidueProjection D i ((L.terminalScalarNormTensorEquiv D m hm i p).symm w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have h (v : T ⊗[A] L.normLattice D.uniformizer i) :
      L.terminalResidueTensorEquiv D i m hm p (L.terminalResidueProjection D i v) =
        L.terminalResidueProjection D i (L.terminalScalarNormTensorEquiv D m hm i p v) := by
    let r := L.terminalResidueScalarComparison D (T := T) i
    change r.symm (L.terminalScalarResidualTensorEquiv D m hm i p
      (r (r.symm (L.tensorResidualProjection D i v)))) =
        r.symm (L.tensorResidualProjection D i (L.terminalScalarNormTensorEquiv D m hm i p v))
    rw [r.apply_symm_apply, (L.terminalScalarResidualTensorEquiv_projection D m hm i p v).1]
  refine ⟨h w, ?_⟩
  apply (L.terminalResidueTensorEquiv D i m hm p).injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

/-- The entire residual Q is preserved over every receiving algebra,
including nilpotents/zero/nonflat tests,through the surjective projection. -/
theorem terminalResidueTensorEquiv_quadratic
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ScalarExtension.quadratic (L.residualQuadratic D i) (L.terminalResidueTensorEquiv D i m hm p z) =
      ScalarExtension.quadratic (L.residualQuadratic D i) z := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨w, rfl⟩ := L.terminalResidueProjection_surjective D i z
  rw [(L.terminalResidueTensorEquiv_projection D i m hm p w).1]
  have h (x : T ⊗[A] L.normLattice D.uniformizer i) :=
    congrArg (fun Q : QuadraticForm T _ => Q x) (L.terminalResidueProjection_quadratic D (T := T) i)
  rw [show ScalarExtension.quadratic (L.residualQuadratic D i)
      (L.terminalResidueProjection D i (L.terminalScalarNormTensorEquiv D m hm i p w)) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
          (L.terminalScalarNormTensorEquiv D m hm i p w) from h _,
    show ScalarExtension.quadratic (L.residualQuadratic D i) (L.terminalResidueProjection D i w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w from h w]
  exact L.terminalScalarNormTensorEquiv_quadratic D m hm i p w

/-- Whole quadratic isometry of the same receiving residual module. -/
def terminalResidueTensorIsometry
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).IsometryEquiv
      (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact { toLinearEquiv := L.terminalResidueTensorEquiv D i m hm p
          map_app' := L.terminalResidueTensorEquiv_quadratic D i m hm p }

/-- Point-group hom using same receiving quotient operators. -/
def terminalResidueTensorHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      (T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[κ] L.Residual D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let r := L.terminalResidueScalarComparison D (T := T) i
  let h := L.terminalScalarResidualTensorHom D m hm i (T := T)
  refine { toFun := L.terminalResidueTensorEquiv D i m hm
           map_one' := ?_, map_mul' := ?_ }
  · apply LinearEquiv.ext
    intro z
    change r.symm ((h 1) (r z)) = z
    rw [map_one]
    exact r.symm_apply_apply z
  · intro p q
    apply LinearEquiv.ext
    intro z
    change r.symm ((h (p*q)) (r z)) =
      r.symm ((h p) (r (r.symm ((h q) (r z)))))
    rw [map_mul, r.apply_symm_apply]
    rfl

/-- The inverse point is the receiving residual inverse operator. -/
theorem terminalResidueTensorEquiv_inv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueTensorEquiv D i m hm (T := T) p⁻¹ =
      (L.terminalResidueTensorEquiv D i m hm p).symm := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact map_inv (L.terminalResidueTensorHom D i m hm (T := T)) p
end LocalDensityMass.BasedLattice
