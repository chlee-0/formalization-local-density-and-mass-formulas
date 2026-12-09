import LocalDensityMass.Foundations.FlatDescent.ResidueFieldScalarRecovery
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldTensorVectors
import LocalDensityMass.Foundations.OrthogonalGroups.SymmetryScalarNaturality

/-! Whole algebraic tensor directions are realized in finite local
étale residue fields, preserving the receiving scalar map and normalized Q. -/
noncomputable section
open Module IsLocalRing Polynomial
open scoped TensorProduct
namespace LocalDensityMass.ScalarExtension
universe u
variable {k K E T M : Type u} [CommRing k] [CommRing K] [CommRing E] [CommRing T]
  [Algebra k K] [Algebra k E] [Algebra k T] [AddCommGroup M] [Module k M]
@[simp] theorem map_comp (φ : K →ₐ[k] E) (ψ : E →ₐ[k] T) (x : K ⊗[k] M) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end LocalDensityMass.ScalarExtension
namespace LocalDensityMass.DyadicBase
universe u
variable {A κ K M : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K]
  [AddCommGroup M] [Module κ M] [Module.Free κ M]
  {r : ℕ} (b : Basis (Fin r) κ M)
include D b
/-- Every nonzero-Q geometric vector is the exact scalar image of an vector over a constructed finite local étale residue field. -/
theorem geometricTensorVector_realization (Q : QuadraticForm κ M) (w : K ⊗[κ] M)
    (hw : ScalarExtension.quadratic (T := K) Q w ≠ 0) :
    ∃ p : A[X], p.Monic ∧ ∃ hf : Module.Finite A (AdjoinRoot p), letI := hf;
      ∃ he : Algebra.Etale A (AdjoinRoot p), letI := he;
      ∃ hl : IsLocalRing (AdjoinRoot p), letI := hl;
      letI : Algebra κ (ResidueField (AdjoinRoot p)) :=
        (D.localEtaleResidueMap (O := AdjoinRoot p)).toAlgebra
      ∃ (σ : ResidueField (AdjoinRoot p) →ₐ[κ] K) (v : ResidueField (AdjoinRoot p) ⊗[κ] M),
        ScalarExtension.map σ v = w ∧
          ScalarExtension.quadratic (T := ResidueField (AdjoinRoot p)) Q v ≠ 0 := by
  obtain ⟨E, hE, vE, hvE, hQE⟩ := FiniteFieldTensor.exists_field_nonzero_norm b Q w hw
  letI := hE
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨p, hp, hf, he, hl, ρ, hρ, _hker⟩ := D.finiteResidueField_realization E
  letI := hf
  letI := he
  letI := hl
  letI : Algebra κ (ResidueField (AdjoinRoot p)) :=
    (D.localEtaleResidueMap (O := AdjoinRoot p)).toAlgebra
  let ψ := D.localEtaleResidueAlgEquiv E ρ hρ
  let σ : ResidueField (AdjoinRoot p) →ₐ[κ] K := E.val.comp ψ.toAlgHom
  let v := ScalarExtension.map ψ.symm.toAlgHom vE
  refine ⟨p, hp, hf, he, hl, σ, v, ?_, ?_⟩
  · change ScalarExtension.map σ (ScalarExtension.map ψ.symm.toAlgHom vE) = w
    rw [ScalarExtension.map_comp]
    have hcomp : σ.comp ψ.symm.toAlgHom = E.val := by
      ext x
      exact congrArg E.val (ψ.apply_symm_apply x)
    rw [hcomp]
    exact hvE
  · exact QuadraticOrthogonal.symmetry_norm_natural Q ψ.symm.toAlgHom vE hQE
end LocalDensityMass.DyadicBase
