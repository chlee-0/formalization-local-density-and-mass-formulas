import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOwnParameterActions
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameterVectorBindings

/-! One whole lift retains identities, all source actions and
the entire tensor scalar square and universal residual-vector binding. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local instance wholeVectorActionsParameterSmooth : Algebra.Smooth A R :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- ONE whole parameter/evaluation payload also binds both complete points. -/
theorem reflectionVectorActionsLift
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
      let O := AdjoinRoot q
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) :=
      ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      ∃ (α : R →ₐ[A] O) (σ : ResidueField O →ₐ[κ] K),
    (((σ.restrictScalars A).comp (D.localEtaleResidueReduction (O := O))).comp α = τ) ∧
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    let p := (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero).map α
    let v := L.localEtaleNormEquiv D i p.vector
    let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
        rw [L.localEtaleNormEquiv_normalized]
        exact p.norm_eq ▸ p.normUnit.isUnit
    (∀ m : ℕ, letI := L.componentResidueRingAlgebra D m
      σ.comp (L.smoothResidueEvaluation D m (D.localEtaleResidueReduction (O := O))
        ((L.localEtalePointEquiv (O := O)).symm
          ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
            (algebraMap A O D.uniformizer) i
            (fun h => D.uniformizer_irreducible.ne_zero
              (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv))) =
        L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ) ∧
    L.reflectionOwnStageBindings (O := O) D i α σ ∧
      L.reflectionOwnMapBindings (O := O) D i α σ ∧
      L.reflectionParameterActions (O := O) D i α σ τ ∧
      L.reflectionParameterVectorBindings (O := O) D i α σ τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨q, hq, hf, he, hl, α, σ, hτ, hTail⟩ := L.reflectionOwnParameterActionsLift D i τ
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot q
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  refine ⟨q, hq, hf, he, hl, α, σ, hτ, ?_⟩
  intro p v hv
  obtain ⟨hEval, hStage, hNative, hActions⟩ := hTail
  exact ⟨hEval, hStage, hNative, hActions,
    L.reflectionParameterVectorBindings_of_parameter (O := O) D i α σ τ hτ⟩

end LocalDensityMass.BasedLattice
