import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FullResidualReflections

/-! The whole quotient projection and the universal
reflection vector retain every coefficient under the parameter map. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance vectorBindingResidualModule : Module κ (L.Residual D i) :=
  L.residualModule D i

section Receiving
variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra A T] [Algebra κ T] [Algebra A U] [Algebra κ U]
  [tT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
  [tU : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ U]

/-- The full norm-to-residual projection commutes with scalars. -/
theorem residueTensorProjection_receiving_natural (σ : T →ₐ[κ] U)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ScalarExtension.map σ (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i (ScalarExtension.map (σ.restrictScalars A) w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a v =>
    simp only [L.residueTensorProjection_tmul, ScalarExtension.map_tmul]
    rfl

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- The entire parameter-map equation gives the same quotient vector for every tensor. -/
theorem residueTensorProjection_parameter_map (α : B →ₐ[A] C) (δ : C →ₐ[A] T)
    (σ : T →ₐ[κ] U) (τ : B →ₐ[A] U) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ((σ.restrictScalars A).comp δ).comp α = τ →
    ∀ w : B ⊗[A] L.normLattice D.uniformizer i,
      ScalarExtension.map σ (L.residueTensorProjection D i
        (ScalarExtension.map δ (ScalarExtension.map α w))) =
      L.residueTensorProjection D i (ScalarExtension.map τ w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro hτ w
  rw [L.residueTensorProjection_receiving_natural]
  apply congrArg (L.residueTensorProjection D (T := U) i)
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul b v =>
    simp only [ScalarExtension.map_tmul]
    exact congrArg (fun a : U => a ⊗ₜ[A] v)
      (congrArg (fun f : B →ₐ[A] U => f b) hτ)
end Receiving

section NativeParameter
variable {O K : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O] [CommRing K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- The same alpha/sigma/tau equation binds the vector to the universal projection. -/
theorem reflectionParameter_residualVector :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) :=
      ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    ∀ (α : R →ₐ[A] O) (σ : ResidueField O →ₐ[κ] K) (τ : R →ₐ[A] K),
      (((σ.restrictScalars A).comp (D.localEtaleResidueReduction (O := O))).comp α = τ) →
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    ScalarExtension.map σ
      (L.localEtaleResidualReflectionVector D i
        (L.localEtaleNormEquiv D i ((pUniversal).map α).vector)) =
      L.residueTensorProjection D (T := K) i ((pUniversal).map τ).vector := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro α σ τ hτ
  rw [L.localEtaleResidualReflectionVector_projection]
  have hδ : IsScalarTower.toAlgHom A O (ResidueField O) =
      D.localEtaleResidueReduction (O := O) := by
    ext o
    rfl
  rw [hδ]
  change ScalarExtension.map σ (L.residueTensorProjection D i
      (ScalarExtension.map (D.localEtaleResidueReduction (O := O))
        (ScalarExtension.map α (pUniversal).vector))) =
    L.residueTensorProjection D (T := K) i (ScalarExtension.map τ (pUniversal).vector)
  exact L.residueTensorProjection_parameter_map D i α
    (D.localEtaleResidueReduction (O := O)) σ τ hτ (pUniversal).vector
end NativeParameter
end LocalDensityMass.BasedLattice
