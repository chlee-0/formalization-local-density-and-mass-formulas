import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen
import LocalDensityMass.Foundations.FlatDescent.ResidueFieldScalarRecovery
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticCompatibility

/-! Whole geometric reflection parameters lift through ONE finite local etale
algebra. The entire localized algebra map and residue scalar map remain.
This is a field-point lift, not a lift on arbitrary nonreduced tests. -/
noncomputable section
open Module IsLocalRing Polynomial
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "P" => L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Every whole algebraic-field point of the reflection open factors
through one finite local etale integral parameter and its residue. -/
theorem reflectionParameterFiniteEtaleLift
    {K : Type u} [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K]
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ q : A[X], q.Monic ∧ ∃ hf : Module.Finite A (AdjoinRoot q), letI := hf;
      ∃ he : Algebra.Etale A (AdjoinRoot q), letI := he;
      ∃ hl : IsLocalRing (AdjoinRoot q), letI := hl;
      letI : Algebra κ (ResidueField (AdjoinRoot q)) :=
        (D.localEtaleResidueMap (O := AdjoinRoot q)).toAlgebra
      letI : Algebra A (ResidueField (AdjoinRoot q)) :=
        ((algebraMap κ (ResidueField (AdjoinRoot q))).comp D.reduction).toAlgebra
      letI : IsScalarTower A κ (ResidueField (AdjoinRoot q)) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      ∃ (α : R →ₐ[A] AdjoinRoot q) (σ : ResidueField (AdjoinRoot q) →ₐ[κ] K),
        ((σ.restrictScalars A).comp (D.localEtaleResidueReduction (O := AdjoinRoot q))).comp α = τ := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let coeff : Fin n → K := PrincipalOpen.coordinates P τ
  let b := Pi.basisFun κ (Fin n)
  let w : K ⊗[κ] (Fin n → κ) := ScalarExtension.coordinateVector b coeff
  obtain ⟨E, hE, v, hv⟩ := FiniteFieldTensor.exists_field b w
  letI := hE
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let coeffE : Fin n → E := (b.baseChange E).equivFun v
  have hc (j : Fin n) : E.val (coeffE j) = coeff j := by
    have hvec : ScalarExtension.coordinateVector b (fun j => E.val (coeffE j)) =
        ScalarExtension.coordinateVector b coeff := by
      calc
        _ = ScalarExtension.map E.val (ScalarExtension.coordinateVector b coeffE) :=
          (ScalarExtension.coordinateVector_natural b E.val coeffE).symm
        _ = ScalarExtension.map E.val v := congrArg (ScalarExtension.map E.val)
          (ScalarExtension.coordinateVector_coordinates b v)
        _ = _ := hv
    have h := congrArg (fun z : K ⊗[κ] (Fin n → κ) => (b.baseChange K).equivFun z) hvec
    simpa only [ScalarExtension.coordinates_coordinateVector] using congrFun h j
  let eA : E →ₐ[A] K := E.val.restrictScalars A
  have hpoly : eA.comp (MvPolynomial.aeval coeffE) = MvPolynomial.aeval coeff := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hc j
  have hnormE : MvPolynomial.aeval coeffE P ≠ 0 := by
    intro hz
    apply (PrincipalOpen.coordinates_unit P τ).ne_zero
    change MvPolynomial.aeval coeff P = 0
    rw [← AlgHom.congr_fun hpoly P, AlgHom.comp_apply, hz, map_zero]
  obtain ⟨q, hq, hf, he, hl, ρ, hρ, _hker⟩ := D.finiteResidueField_realization E
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot q
  choose lift hlift using (fun j : Fin n => hρ (coeffE j))
  have hρpoly : ρ.comp (MvPolynomial.aeval lift) = MvPolynomial.aeval coeffE := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hlift j
  have hπE : algebraMap A E D.uniformizer = 0 := by
    change algebraMap κ E (D.reduction D.uniformizer) = 0
    rw [D.reduction_uniformizer, map_zero]
  letI : IsLocalHom ρ.toRingHom := LocalEtaleResidue.reductionLocalHom D.uniformizer
    D.uniformizer_irreducible.maximalIdeal_eq hπE ρ
  have hu : IsUnit (MvPolynomial.aeval lift P) := by
    apply isUnit_of_map_unit ρ.toRingHom
    change IsUnit (ρ (MvPolynomial.aeval lift P))
    rw [show ρ (MvPolynomial.aeval lift P) = MvPolynomial.aeval coeffE P from
      AlgHom.congr_fun hρpoly P]
    exact isUnit_iff_ne_zero.mpr hnormE
  let α : R →ₐ[A] O := PrincipalOpen.lift P ⟨lift, hu⟩
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let σ : ResidueField O →ₐ[κ] K :=
    E.val.comp (D.localEtaleResidueAlgEquiv E ρ hρ).toAlgHom
  have hσ (o : O) : σ (residue O o) = E.val (ρ o) :=
    congrArg E.val (D.localEtaleResidueAlgEquiv_residue E ρ hρ o)
  refine ⟨q, hq, hf, he, hl, α, σ, ?_⟩
  apply IsLocalization.algHom_ext (Submonoid.powers P)
  apply MvPolynomial.algHom_ext
  intro j
  change σ (residue O (PrincipalOpen.lift P ⟨lift, hu⟩
    (algebraMap (MvPolynomial (Fin n) A) R (MvPolynomial.X j)))) = coeff j
  rw [hσ, PrincipalOpen.lift_algebraMap, MvPolynomial.aeval_X, hlift]
  exact hc j

/-- The exact geometric parameter has the same whole residue
factorization, before any reflection action or derivative is computed. -/
theorem reflectionParameterGeometricLift
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A (AlgebraicClosure κ) :=
        ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
      R →ₐ[A] AlgebraicClosure κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : Module A (AlgebraicClosure κ) := Algebra.toModule
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ q : A[X], q.Monic ∧ ∃ hf : Module.Finite A (AdjoinRoot q), letI := hf;
      ∃ he : Algebra.Etale A (AdjoinRoot q), letI := he;
      ∃ hl : IsLocalRing (AdjoinRoot q), letI := hl;
      letI : Algebra κ (ResidueField (AdjoinRoot q)) :=
        (D.localEtaleResidueMap (O := AdjoinRoot q)).toAlgebra
      letI : Algebra A (ResidueField (AdjoinRoot q)) :=
        ((algebraMap κ (ResidueField (AdjoinRoot q))).comp D.reduction).toAlgebra
      letI : IsScalarTower A κ (ResidueField (AdjoinRoot q)) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      ∃ (α : R →ₐ[A] AdjoinRoot q) (σ : ResidueField (AdjoinRoot q) →ₐ[κ] (AlgebraicClosure κ)),
        ((σ.restrictScalars A).comp (D.localEtaleResidueReduction (O := AdjoinRoot q))).comp α = τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : Module A (AlgebraicClosure κ) := Algebra.toModule
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact L.reflectionParameterFiniteEtaleLift D i τ

end LocalDensityMass.BasedLattice
