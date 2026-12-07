import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionParameterLift
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidueFamily
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.LinearAlgebraUnramifiedReflection
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationNaturality

/-! The same lifted whole parameter yields the integral reflection.
Both matrix arrays and the entire residue evaluation remain.
No independent residual symmetry identity or differential is asserted. -/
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
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pReflection" => L.reflectionMatrixPoint D.uniformizer i
  D.uniformizer_irreducible.ne_zero pUniversal
local instance nativeParameterSmooth : Algebra.Smooth A R :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

section IntegralParameter
variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O]

/-- The full tensor point is the receiving point of its same vector. -/
theorem reflectionParameter_point (α : R →ₐ[A] O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    let p := (pUniversal).map α
    let v := L.localEtaleNormEquiv D i p.vector
    let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
        rw [L.localEtaleNormEquiv_normalized]
        exact p.norm_eq ▸ p.normUnit.isUnit
    p = L.localEtaleReflectionPoint D i v hv := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  apply L.tensorReflectionPoint_eq_of_vector_eq
  exact ((L.localEtaleNormEquiv D i).symm_apply_apply _).symm

/-- Both matrix arrays equal the integral reflection. -/
theorem reflectionParameter_matrix (α : R →ₐ[A] O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    let p := (pUniversal).map α
    let v := L.localEtaleNormEquiv D i p.vector
    let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
        rw [L.localEtaleNormEquiv_normalized]
        exact p.norm_eq ▸ p.normUnit.isUnit
    NaiveOrthogonal.Point.mapHom L.gram α pReflection =
    (L.localEtalePointEquiv (O := O)).symm
      ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
        (algebraMap A O D.uniformizer) i
        (fun h => D.uniformizer_irreducible.ne_zero
          (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  intro p v hv
  change (pReflection).map L.gram α = _
  calc
    _ = L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero p :=
      (L.reflectionMatrixPoint_natural D.uniformizer i
        D.uniformizer_irreducible.ne_zero α pUniversal).symm
    _ = L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv) :=
      congrArg (fun z => L.reflectionMatrixPoint D.uniformizer i
        D.uniformizer_irreducible.ne_zero z) (L.reflectionParameter_point D i α)
    _ = _ := (L.localEtaleReflectionPoint_matrix D i v hv).symm

end IntegralParameter

/-- The whole field parameter lift retains the entire same residue evaluation
of the integral reflection, for every stage m at once. -/
theorem scheme_reflectionParameterFiniteEtaleLift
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
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    let p := (pUniversal).map α
    let v := L.localEtaleNormEquiv D i p.vector
    let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
        rw [L.localEtaleNormEquiv_normalized]
        exact p.norm_eq ▸ p.normUnit.isUnit
    ∀ m : ℕ, letI := L.componentResidueRingAlgebra D m
      σ.comp (L.smoothResidueEvaluation D m
        (D.localEtaleResidueReduction (O := O))
    ((L.localEtalePointEquiv (O := O)).symm
      ((L.localEtaleLattice (O := O)).integralReflectionNaivePoint
        (algebraMap A O D.uniformizer) i
        (fun h => D.uniformizer_irreducible.ne_zero
          (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))) v hv))) = L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨q, hq, hf, he, hl, α, σ, hτ⟩ := L.reflectionParameterFiniteEtaleLift D i τ
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot q
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨q, hq, hf, he, hl, α, σ, hτ, ?_⟩
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  intro p v hv m
  letI := L.componentResidueRingAlgebra D m
  have h := L.smoothResidueEvaluation_integral_receiving_natural D m
    pReflection α (D.localEtaleResidueReduction (O := O)) σ
  have hmatrix := congrArg (fun z => σ.comp (L.smoothResidueEvaluation D m
    (D.localEtaleResidueReduction (O := O)) z))
    (L.reflectionParameter_matrix D i α)
  have hparameter := congrArg (fun θ : R →ₐ[A] K =>
    L.smoothResidueEvaluation D m θ pReflection) hτ
  exact hmatrix.symm.trans (h.trans hparameter)

end LocalDensityMass.BasedLattice
