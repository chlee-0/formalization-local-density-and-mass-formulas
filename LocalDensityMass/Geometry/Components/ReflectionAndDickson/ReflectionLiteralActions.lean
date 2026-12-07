import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionVectorActions
import LocalDensityMass.Foundations.OrthogonalGroups.SymmetryScalarNaturality
import LocalDensityMass.Foundations.GroupSchemes.LiteralIdentity
import LocalDensityMass.Foundations.AffineGeometry.Points.LiteralPointMap

/-! The K-symmetry of the universal reflection residue point.
All other full factors are identities. No lift or nonzero-vector certificate
is an input of the field theorem. All data come from the same whole lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable {K : Type u} [Field K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- The symmetry uses the literal universal residual vector; all other full factors are one. -/
def reflectionLiteralActions
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  let w := L.residueTensorProjection D (T := K) i ((pUniversal).map τ).vector
  ∃ hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) w ≠ 0,
    ∀ (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m),
      L.reflectionFullQuadraticPoint D i m hm i τ =
        QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i) w hw ∧
      ∀ j : ℕ, j ≠ i →
        letI := L.residualModule D j
        L.reflectionFullQuadraticPoint D i m hm j τ = 1

section IntegralBindings
variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O]

/-- Use all three bindings for the same alpha/sigma/tau to identify the literal formula. -/
theorem reflectionLiteralActions_of_bindings (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) :
    L.reflectionOwnMapBindings (O := O) D i α σ →
    L.reflectionParameterActions (O := O) D i α σ τ →
    L.reflectionParameterVectorBindings (O := O) D i α σ τ →
      L.reflectionLiteralActions D i τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro hNative hActions hVector
  let p := (pUniversal).map α
  let v := L.localEtaleNormEquiv D i p.vector
  let hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue
      (algebraMap A O D.uniformizer) i v) := by
    rw [L.localEtaleNormEquiv_normalized]
    exact p.norm_eq ▸ p.normUnit.isUnit
  let w := L.localEtaleResidualReflectionVector (O := O) D i v
  let wK := L.residueTensorProjection D (T := K) i ((pUniversal).map τ).vector
  dsimp only [reflectionOwnMapBindings] at hNative
  dsimp only [reflectionParameterActions] at hActions
  dsimp only [reflectionParameterVectorBindings] at hVector
  have hvec : ScalarExtension.map σ w = wK := hVector.2
  have hn := QuadraticOrthogonal.symmetry_norm_natural (L.residualQuadratic D i) σ w
    (L.localEtaleResidualReflectionVector_ne_zero (O := O) D i v hv)
  have hwK : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) wK ≠ 0 :=
    hvec ▸ hn
  have hIndependent := L.residualSymmetryPoint_literal (O := O) D i v hv
  have hNativeMapped := congrArg (L.literalPointMap (O := O) D i σ) hIndependent
  rw [L.literalPointMap_eq (O := O) D i σ] at hNativeMapped
  have hLiteral := hNativeMapped.trans (QuadraticOrthogonal.symmetryPoint_natural
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ w
    (L.localEtaleResidualReflectionVector_ne_zero (O := O) D i v hv))
  have hMapped := hNative.2.trans hLiteral
  dsimp only [reflectionLiteralActions]
  refine ⟨hwK, ?_⟩
  intro m hm
  constructor
  · exact (hActions m hm).1.trans (by simpa only [hvec] using hMapped)
  · exact (hActions m hm).2
end IntegralBindings

/-- Field parameters have the formula from one internal whole lift. -/
theorem reflectionLiteralFieldActions [Algebra.IsAlgebraic κ K]
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) : L.reflectionLiteralActions D i τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨q, hq, hf, he, hl, α, σ, hτ, hTail⟩ := L.reflectionVectorActionsLift D i τ
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot q
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hEval, hStage, hNative, hActions, hVector⟩ := hTail
  exact L.reflectionLiteralActions_of_bindings (O := O) D i α σ τ hNative hActions hVector

end LocalDensityMass.BasedLattice
