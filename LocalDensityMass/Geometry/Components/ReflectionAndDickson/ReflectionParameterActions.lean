import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceiving
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameter
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameterOwnPoint

/-! Full source-family own/other actions from the whole alpha/sigma parameter
equation in abstract finite etale local O. No caller point or lift certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable {O K : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O] [Field K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pReflection" => L.reflectionMatrixPoint D.uniformizer i
  D.uniformizer_irreducible.ne_zero
  (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero)

local instance parameterActionsSmooth : Algebra.Smooth A R :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Exact and every other full action for the same alpha and sigma. -/
def reflectionParameterActions (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  let own := L.reflectionParameterOwnPoint (O := O) D i α
  let mapped := QuadraticOrthogonal.pointMap
    (A := κ) (M := L.Residual D i) (T := ResidueField O) (U := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ own
  ∀ (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m),
    L.reflectionFullQuadraticPoint D i m hm i τ = mapped ∧
    ∀ j : ℕ, j ≠ i →
      letI := L.residualModule D j
      L.reflectionFullQuadraticPoint D i m hm j τ = 1

/-- Derive evaluations from the whole parameter equation, then use the identity. -/
theorem reflectionParameterActions_of_parameter (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) :=
      ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((σ.restrictScalars A).comp (D.localEtaleResidueReduction (O := O))).comp α = τ) →
      L.reflectionParameterActions (O := O) D i α σ τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro hτ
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
  let pn : NaiveOrthogonal.Point L.gram O :=
    (L.localEtalePointEquiv (O := O)).symm
      ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
        (algebraMap A O D.uniformizer) i
        (fun h => D.uniformizer_irreducible.ne_zero
          (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv)
  dsimp only [reflectionParameterActions]
  intro m hm
  letI := L.componentResidueRingAlgebra D m
  have hEval : σ.comp (L.smoothResidueEvaluation D m
      (D.localEtaleResidueReduction (O := O)) pn) =
      L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ := by
    have h := L.smoothResidueEvaluation_integral_receiving_natural D m
      pReflection α (D.localEtaleResidueReduction (O := O)) σ
    have hmatrix := congrArg (fun z => σ.comp (L.smoothResidueEvaluation D m
      (D.localEtaleResidueReduction (O := O)) z))
      (L.reflectionParameter_matrix D i α)
    have hparameter := congrArg (fun θ : R →ₐ[A] K =>
      L.smoothResidueEvaluation D m θ pReflection) hτ
    exact hmatrix.symm.trans (h.trans hparameter)
  have hAll (j : ℕ) :
      letI := L.residualModule D j
      letI := L.residualModule_tower D j
      letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
      letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
      L.reflectionFullQuadraticPoint D i m hm j τ =
        QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D j) (L.residualQuadratic D j) σ
          (L.localEtaleReflectionQuadraticPoint (O := O) D i j m hm v hv) := by
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
    have h := L.reflectionFullQuadraticPoint_of_evaluation D i m hm j τ
      (L.smoothResidueEvaluation D m (D.localEtaleResidueReduction (O := O)) pn) σ hEval
    have hn : QuadraticOrthogonal.represented (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
        ((L.smoothResidueEvaluation D m (D.localEtaleResidueReduction (O := O)) pn).comp
          (L.residueQuadraticCoordinates D m hm j)) =
        L.localEtaleQuadraticPoint (O := O) D j m hm pn := rfl
    have hp := congrArg (L.localEtaleQuadraticPoint (O := O) D j m hm)
      (L.localEtaleReflectionPoint_matrix (O := O) D i v hv)
    have ht := hp.trans (L.localEtaleReflectionQuadraticPoint_eq (O := O) D i j m hm v hv).symm
    exact h.trans (congrArg (QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j) σ) (hn.trans ht))
  constructor
  · letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    have he := (L.localEtaleReflectionQuadraticPoint_own (O := O) D i m hm v hv).trans
      (L.residualSymmetryPoint_eq (O := O) D i v hv).symm
    have hown := L.reflectionParameterOwnPoint_eq (O := O) D i α
    exact (hAll i).trans (congrArg (QuadraticOrthogonal.pointMap
      (A := κ) (M := L.Residual D i) (T := ResidueField O) (U := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ) (he.trans hown.symm))
  · intro j hji
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
    exact (hAll j).trans ((congrArg (QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j) σ) (L.localEtaleReflectionQuadraticPoint_other
        (O := O) D i j m hm hji v hv)).trans (map_one _))

end LocalDensityMass.BasedLattice
