import LocalDensityMass.Geometry.Smoothening.ResidueQuadraticSmoothLiftBasic
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationBasic
import LocalDensityMass.Geometry.Residual.UnramifiedResidualActions
import LocalDensityMass.Geometry.Residual.UnramifiedResidualQuotient

/-! Unramified quotients recover the same receiving quadratic actions,
with whole projection squares and full target coordinates. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
/-- The whole norm action is the integral isometry action. -/
theorem localEtaleNormEquiv_action (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    L.localEtaleNormEquiv D (O := O) i (L.smoothPointNormTensorEquiv D i p w) =
      ((L.localEtaleLattice (O := O)).originalPointIsometry (L.localEtalePointEquiv (O := O) p)).normEquiv
        (algebraMap A O D.uniformizer) i (L.localEtaleNormEquiv D (O := O) i w) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  apply Subtype.ext
  change L.scalarSubmoduleMap _ (L.smoothPointNormTensorEquiv D i p w) = _
  rw [(L.smoothPointNormTensorEquiv_coordinates D i p w).1]
  rfl

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The whole receiving norm reduction agrees with the quotient projection. -/
theorem localEtaleResidualEquiv_projection (w : O ⊗[A] L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    L.localEtaleResidualEquiv D (O := O) i
      (L.residueTensorProjection D i (ScalarExtension.map (IsScalarTower.toAlgHom A O (ResidueField O)) w)) =
        Submodule.Quotient.mk (L.localEtaleNormEquiv D (O := O) i w) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  letI : Module (ResidueField O) (native.Residual dn i) := native.residualModule dn i
  letI : IsScalarTower O (ResidueField O) (native.Residual dn i) := native.residualModule_tower dn i
  let e : O ⊗[A] L.normLattice D.uniformizer i ≃ₗ[O] native.normLattice dn.uniformizer i :=
    L.localEtaleNormEquiv D i
  let q := (native.quadraticKernel dn i).mkQ
  change L.localEtaleResidualEquiv D (O := O) i
    (L.residueTensorProjection D i (ScalarExtension.map (IsScalarTower.toAlgHom A O (ResidueField O)) w)) = q (e w)
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a x =>
    rw [ScalarExtension.map_tmul, L.residueTensorProjection_tmul, L.localEtaleResidualEquiv_tmul_mk]
    let y : native.normLattice dn.uniformizer i := e (1 ⊗ₜ[A] x)
    have hs : residue O a • (q y : native.Residual dn i) = a • (q y : native.Residual dn i) := by
      change algebraMap O (ResidueField O) a • _ = _
      exact IsScalarTower.algebraMap_smul (A := ResidueField O) a _
    change residue O a • (q y : native.Residual dn i) = q (e (a ⊗ₜ[A] x))
    rw [hs, ← q.map_smul]
    apply congrArg q
    change a • e (1 ⊗ₜ[A] x) = e (a ⊗ₜ[A] x)
    calc
      _ = e (a • ((1 : O) ⊗ₜ[A] x)) := (e.map_smul _ _).symm
      _ = _ := by congr 1; simp only [smul_tmul', smul_eq_mul, mul_one]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Residual points act on every norm quotient representative. -/
theorem localEtalePointResidualHom_mk (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    ∀ x : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i,
    (L.localEtalePointResidualHom D (O := O) i p).val (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (((L.localEtaleLattice (O := O)).originalPointIsometry (L.localEtalePointEquiv (O := O) p)).normEquiv
          (algebraMap A O D.uniformizer) i x) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro x
  rfl

/-- The same quotient action intertwines the receiving quadratic action on every vector. -/
theorem localEtaleResidualEquiv_action (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    L.localEtaleResidualEquiv D (O := O) i (L.changedResidualTensorEquiv D (T := ResidueField O) i p z) =
      (L.localEtalePointResidualHom D (O := O) i p).val (L.localEtaleResidualEquiv D (O := O) i z) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro z
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
    ((L.localEtaleLattice (O := O)).quadraticKernel (D.localEtaleBase O) i)
    (L.localEtaleResidualEquiv D (O := O) i z)
  obtain ⟨w, rfl⟩ := (L.localEtaleNormEquiv D (O := O) i).surjective x
  have hz : z = L.residueTensorProjection D i
      (ScalarExtension.map (IsScalarTower.toAlgHom A O (ResidueField O)) w) := by
    apply (L.localEtaleResidualEquiv D (O := O) i).injective
    rw [L.localEtaleResidualEquiv_projection]
    exact hx.symm
  rw [hz, L.changedResidualTensorEquiv_projection]
  change L.localEtaleResidualEquiv D (O := O) i (L.residueTensorProjection D i
    (TensorActionScalarChange.action (L.smoothPointNormTensorEquiv D i p)
      (ScalarExtension.map (IsScalarTower.toAlgHom A O (ResidueField O)) w))) = _
  rw [TensorActionScalarChange.action_map, L.localEtaleResidualEquiv_projection,
    L.localEtaleResidualEquiv_projection]
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let q : native.normLattice (algebraMap A O D.uniformizer) i → native.Residual dn i :=
    fun v => Submodule.Quotient.mk v
  have hn := L.localEtaleNormEquiv_action D (O := O) i p w
  have hp := L.localEtalePointResidualHom_mk D (O := O) i p
    (L.localEtaleNormEquiv D (O := O) i w)
  exact (congrArg q hn).trans hp.symm

/-- The true inverse has the same whole receiving quotient action square. -/
theorem localEtaleResidualEquiv_action_symm (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    L.localEtaleResidualEquiv D (O := O) i ((L.changedResidualTensorEquiv D (T := ResidueField O) i p).symm z) =
      (L.localEtalePointResidualHom D (O := O) i p).val.symm (L.localEtaleResidualEquiv D (O := O) i z) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  intro z
  apply (L.localEtalePointResidualHom D (O := O) i p).val.injective
  rw [← L.localEtaleResidualEquiv_action, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.DyadicBase
variable {A κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
variable (D : DyadicBase A κ)

/-- Reduction with the residue field-residue scalar convention. -/
def localEtaleResidueReduction :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    O →ₐ[A] ResidueField O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  exact { residue O with commutes' := fun a => (D.localEtaleResidueMap_reduction (O := O) a).symm }

end LocalDensityMass.DyadicBase

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- The old lift reduces through the residue map. -/
def localEtaleResidueEvaluation (m : ℕ) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
      (fun a => D.localEtaleResidueMap_reduction (O := O) a)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] ResidueField O := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  exact L.smoothResidueEvaluation D m (D.localEtaleResidueReduction (O := O)) p

/-- Full target point of the reduction. -/
def localEtaleQuadraticPoint (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    letI := L.componentResidueRingAlgebra D m
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  exact QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    ((L.localEtaleResidueEvaluation D m p).comp (L.residueQuadraticCoordinates D m hm i))

/-- Both full target matrices recover the quotient action on every vector of the same quotient. -/
theorem localEtaleQuadraticCoordinates_action (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (p : NaiveOrthogonal.Point L.gram O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let q := L.localEtaleQuadraticPoint D i m hm p
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    L.localEtaleResidualEquiv D (O := O) i
      (NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange (ResidueField O)) q.val z) =
      (L.localEtalePointResidualHom D (O := O) i p).val (L.localEtaleResidualEquiv D (O := O) i z) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  intro q z
  have h := L.residueQuadraticCoordinates_smoothLift D m hm i
    (D.localEtaleResidueReduction (O := O)) p
  have hq : q = L.smoothResidueQuadraticPointHom D i
      (D.localEtaleResidueReduction (O := O)) p := h
  rw [hq]
  have he : NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange (ResidueField O))
      (L.smoothResidueQuadraticPointHom D i (D.localEtaleResidueReduction (O := O)) p).val =
        L.changedResidualTensorEquiv D (T := ResidueField O) i p :=
    QuadraticOrthogonal.isometryPoint_linear (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.changedResidualTensorIsometry D i p)
  rw [he]
  exact L.localEtaleResidualEquiv_action D i p z

end LocalDensityMass.BasedLattice
