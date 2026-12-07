import LocalDensityMass.Foundations.FlatDescent.ResidueTensorComparisonBasic
import LocalDensityMass.Geometry.Residual.ScalarResidualQuotient
import LocalDensityMass.Foundations.FlatDescent.ResidueTensorScalarTowerBasic

/-! Residue-field tensor quotients of the same canonical spaces.
The residue inclusion, scalar action and full quadratic polynomial agree. -/
noncomputable section
open TensorProduct Module IsLocalRing
universe u
namespace LocalDensityMass.DyadicBase
variable {A κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

/-- The κ embeds in the receiving residue field through A→O. -/
def localEtaleResidueMap : κ →+* ResidueField O := by
  letI : IsLocalHom (algebraMap A O) := LocalEtaleResidue.scalarLocalHom
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (ResidueField.map (algebraMap A O)).comp D.residueFieldAlgEquiv.symm.toRingHom

/-- Every scalar has the same receiving residue value. -/
theorem localEtaleResidueMap_reduction (a : A) :
    D.localEtaleResidueMap (O := O) (D.reduction a) = residue O (algebraMap A O a) := by
  letI : IsLocalHom (algebraMap A O) := LocalEtaleResidue.scalarLocalHom
  letI : Algebra A κ := D.reduction.toAlgebra
  change ResidueField.map (algebraMap A O) (D.residueFieldAlgEquiv.symm (D.reduction a)) = _
  rw [← D.residueFieldAlgEquiv_residue, D.residueFieldAlgEquiv.symm_apply_apply]
  exact ResidueField.map_residue _ a

/-- The residue inclusion retains the reduction tower. -/
theorem localEtaleResidueMap_tower :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    IsScalarTower A κ (ResidueField O) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact (D.localEtaleResidueMap_reduction a).symm
end LocalDensityMass.DyadicBase

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
    (L : BasedLattice A F n) (D : DyadicBase A κ)

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- κ′ tensor_κ V_i is the quotient, with full receiving scalars. -/
def localEtaleResidualEquiv (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Module κ (L.Residual D i) := L.residualModule D i
    letI : Module (ResidueField O) ((L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i) :=
      (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    (ResidueField O) ⊗[κ] L.Residual D i ≃ₗ[ResidueField O]
      (L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := D.localEtaleResidueMap_tower
  letI : Module κ (L.Residual D i) := L.residualModule D i
  letI : IsScalarTower A κ (L.Residual D i) := L.residualModule_tower D i
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  letI : Module (ResidueField O) (native.Residual dn i) := native.residualModule dn i
  letI : IsScalarTower O (ResidueField O) (native.Residual dn i) := native.residualModule_tower dn i
  let old := L.Residual D i
  let new := native.Residual dn i
  let r := ScalarResidualQuotient.residueTensorEquiv A κ (ResidueField O) old D.reduction_surjective
  let c := AlgebraTensorModule.cancelBaseChange A O (ResidueField O) (ResidueField O) old
  let e := (L.localEtaleIntegralResidualEquiv D (O := O) i).baseChange O (ResidueField O) (O ⊗[A] old) new
  let s := ScalarResidualQuotient.residueTensorEquiv O (ResidueField O) (ResidueField O) new
    (residue_surjective (R := O))
  exact r.trans (c.symm.trans (e.trans (s.symm.trans (TensorProduct.lid (ResidueField O) new))))
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- All receiving residue coefficients retain the quotient representative. -/
theorem localEtaleResidualEquiv_tmul_mk (i : ℕ) (s : ResidueField O)
    (x : L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Module κ (L.Residual D i) := L.residualModule D i
    letI : Module (ResidueField O) ((L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i) :=
      (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    L.localEtaleResidualEquiv D (O := O) i (s ⊗ₜ[κ] Submodule.Quotient.mk x) =
      s • (Submodule.Quotient.mk (L.localEtaleNormEquiv D (O := O) i ((1 : O) ⊗ₜ[A] x)) :
        (L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := D.localEtaleResidueMap_tower
  letI : Module κ (L.Residual D i) := L.residualModule D i
  letI : IsScalarTower A κ (L.Residual D i) := L.residualModule_tower D i
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  letI : Module (ResidueField O) (native.Residual dn i) := native.residualModule dn i
  letI : IsScalarTower O (ResidueField O) (native.Residual dn i) := native.residualModule_tower dn i
  simp only [localEtaleResidualEquiv, LinearEquiv.trans_apply,
    ScalarResidualQuotient.residueTensorEquiv_tmul,
    AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, localEtaleIntegralResidualEquiv_tmul_mk,
    ScalarResidualQuotient.residueTensorEquiv_symm_tmul, TensorProduct.lid_tmul]
  let v : native.normLattice dn.uniformizer i := L.localEtaleNormEquiv D (O := O) i ((1 : O) ⊗ₜ[A] x)
  exact (congrArg (TensorProduct.lid (ResidueField O) (native.Residual dn i))
    (ScalarResidualQuotient.residueTensorEquiv_symm_tmul O (ResidueField O) (ResidueField O)
      (native.Residual dn i) (residue_surjective (R := O)) s
      (Submodule.Quotient.mk v : native.Residual dn i))).trans (TensorProduct.lid_tmul _ _)

/-- The entire scalar-extended quadratic polynomial is the quotient form. -/
theorem localEtaleResidualEquiv_quadratic (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Module κ (L.Residual D i) := L.residualModule D i
    letI : Module (ResidueField O) ((L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i) :=
      (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    ((L.localEtaleLattice (O := O)).residualQuadratic (D.localEtaleBase O) i).comp
      (L.localEtaleResidualEquiv D (O := O) i).toLinearMap =
      ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := D.localEtaleResidueMap_tower
  letI : Module κ (L.Residual D i) := L.residualModule D i
  letI : IsScalarTower A κ (L.Residual D i) := L.residualModule_tower D i
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  letI : Module (ResidueField O) (native.Residual dn i) := native.residualModule dn i
  letI : IsScalarTower O (ResidueField O) (native.Residual dn i) := native.residualModule_tower dn i
  apply baseChange_ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
  rw [QuadraticMap.comp_apply]
  change native.residualQuadratic dn i (L.localEtaleResidualEquiv D (O := O) i
    ((1 : ResidueField O) ⊗ₜ[κ] Submodule.Quotient.mk x)) = _
  rw [L.localEtaleResidualEquiv_tmul_mk, one_smul]
  change residue O ((L.localEtaleLattice (O := O)).integralQValue
    (algebraMap A O D.uniformizer) i (L.localEtaleNormEquiv D (O := O) i ((1 : O) ⊗ₜ[A] x))) = _
  rw [ScalarExtension.quadratic_tmul, L.residualQuadratic_mk,
    L.localEtaleNormEquiv_normalized (O := O) D i ((1 : O) ⊗ₜ[A] x)]
  simp only [tensorNormalizedQuadratic_tmul, mul_one]
  exact (D.localEtaleResidueMap_reduction (O := O) (L.integralQValue D.uniformizer i x)).symm
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The entire polar bilinear form agrees over every receiving tensor coefficient. -/
theorem localEtaleResidualEquiv_polar (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI : Module κ (L.Residual D i) := L.residualModule D i
    letI : Module (ResidueField O) ((L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i) :=
      (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    (((L.localEtaleLattice (O := O)).residualQuadratic (D.localEtaleBase O) i).comp
      (L.localEtaleResidualEquiv D (O := O) i).toLinearMap).polarBilin =
      LinearMap.BilinForm.baseChange (ResidueField O) (L.residualQuadratic D i).polarBilin := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := D.localEtaleResidueMap_tower
  letI : Module κ (L.Residual D i) := L.residualModule D i
  letI : IsScalarTower A κ (L.Residual D i) := L.residualModule_tower D i
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  letI : Module (ResidueField O) (native.Residual dn i) := native.residualModule dn i
  letI : IsScalarTower O (ResidueField O) (native.Residual dn i) := native.residualModule_tower dn i
  rw [L.localEtaleResidualEquiv_quadratic D i]
  exact ScalarExtension.quadratic_polar (L.residualQuadratic D i)
end LocalDensityMass.BasedLattice
