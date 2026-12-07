import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorBinding

/-! Retain the entire tensor scalar square and native/universal residual vector
for the same full parameter map. No point, lift or vector certificate is added. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable {O K : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O] [CommRing K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Whole tensor naturality and the literal universal residual-vector binding. -/
def reflectionParameterVectorBindings (α : R →ₐ[A] O)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  (∀ w : R ⊗[A] L.normLattice D.uniformizer i,
    ScalarExtension.map σ (L.residueTensorProjection D i
      (ScalarExtension.map (D.localEtaleResidueReduction (O := O))
        (ScalarExtension.map α w))) =
      L.residueTensorProjection D (T := K) i (ScalarExtension.map τ w)) ∧
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  ScalarExtension.map σ (L.localEtaleResidualReflectionVector D i
    (L.localEtaleNormEquiv D i ((pUniversal).map α).vector)) =
      L.residueTensorProjection D (T := K) i ((pUniversal).map τ).vector

/-- Apply the two checked vector laws to the same entire parameter equation. -/
theorem reflectionParameterVectorBindings_of_parameter (α : R →ₐ[A] O)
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
      L.reflectionParameterVectorBindings (O := O) D i α σ τ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) :=
    ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  intro hτ
  dsimp only [reflectionParameterVectorBindings]
  constructor
  · exact L.residueTensorProjection_parameter_map D i α
      (D.localEtaleResidueReduction (O := O)) σ τ hτ
  · exact L.reflectionParameter_residualVector (O := O) D i α σ τ hτ

end LocalDensityMass.BasedLattice
