import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponentCoordinates
import LocalDensityMass.Geometry.Residual.EvenResidualIdentityActors

/-! Supported residual symmetries have source preimages with the same
canonical reflection component. Entire old source and target triangles survive. -/
noncomputable section
open Module IsLocalRing CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance canonicalResidualGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance canonicalResidualHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance canonicalResidualFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The canonical reduced identity coordinates give the group
unit, so scalar changes of these entire points need no matrix unfolding. -/
theorem residualReducedIdentityPoint (i : ℕ) (K : Type u) [CommRing K] [Algebra κ K] [IsReduced K] :
    letI := L.residualModule D i
    (1 : AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) =
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K 1) := by
  symm
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i) (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_mono D i
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  apply (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp
  rw [MonObj.one_comp]
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  apply (AffineEtaleReduction.coordinatesEquiv (L.residualQuadraticRing D i)).injective
  change AffineEtaleReduction.coordinates (L.residualQuadraticRing D i)
    (AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K 1) ≫
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticQuotient D i)) =
    AffineEtaleReduction.coordinates (L.residualQuadraticRing D i) 1
  rw [← AffineEtaleReduction.affineMap_comp,AffineEtaleReduction.coordinates_affineMap,
    L.residualReducedQuadraticPointCoordinates_comp,AffineEtaleReduction.coordinates_one]
  apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).injective
  rw [Equiv.apply_symm_apply]
  exact (QuadraticOrthogonal.represented_one (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).symm

open Lean Meta Elab Tactic in
/-- Entire other-factor unit equation before specializing the etale algebra. -/
theorem localEtaleResidualProductReflection_other_unit {O : Type u}
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    (i j : ℕ) (hji : j ≠ i) :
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
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    (L.localEtaleResidualProductPoint D m hm
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v _hv)) ≫ L.residualProductProjection D j) = 1 := by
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
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
  intro native dn v hv
  have hunit := L.residualReducedIdentityPoint D j (ResidueField O)
  have hother := L.localEtaleResidualProductReflection_other D i j m hm hji v hv
  -- Assemble only ordinary equality composition from the two proved
  -- statements. Explicit arguments avoid deep elaborator matching; the
  -- kernel checks the resulting complete Eq.trans/Eq.symm term.
  run_tac do
    withMainContext do
      let mut unitData : Option (Expr × Expr) := none
      let mut otherData : Option (Expr × Expr) := none
      for d in ← getLCtx do
        if d.userName.eraseMacroScopes.toString == "hunit" then
          unitData := some (d.toExpr,d.type)
        if d.userName.eraseMacroScopes.toString == "hother" then
          otherData := some (d.toExpr,d.type)
      let some (hu,ut) := unitData | throwError "missing proved unit equation"
      let some (ho,ot) := otherData | throwError "missing proved reflection equation"
      let ut ← whnf ut
      let ot ← whnf ot
      unless ut.isAppOfArity ``Eq 3 && ot.isAppOfArity ``Eq 3 do
        throwError "expected equality statements"
      let us := ut.getAppArgs
      let os := ot.getAppArgs
      let ls := ot.getAppFn.constLevels!
      let hs := mkAppN (mkConst ``Eq.symm ls) #[us[0]!,us[1]!,us[2]!,hu]
      let proof := mkAppN (mkConst ``Eq.trans ls) #[os[0]!,os[1]!,os[2]!,us[1]!,ho,hs]
      (← getMainGoal).assign proof
      replaceMainGoal []

/-- Every supported symmetry has a source preimage whose
component is the OLD canonical c_i, with entire scheme triangles. -/
theorem exists_canonicalSourceResidualSymmetryLift (i : ℕ) (hi : i ∈ L.residualIndices D) :
    letI := L.residualModule D i
    ∀ (w : AlgebraicClosure κ ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i) w ≠ 0),
      ∃ g : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.componentResidueObject D m,
        g ≫ L.residualProductMap D m hm = L.residualSymmetryPoint D i (AlgebraicClosure κ) w hw ≫ L.residualSupportedFactor D i ∧
        g ≫ L.residueComponentGroupMap D m = L.constantLabelPoint D m hm (L.reflectionComponentElement D m i hi) := by
  letI := L.residualModule D i
  intro w hw
  obtain ⟨q,hq,hf,he,hl,σ,v,hv,hQv⟩ :=
    D.geometricTensorVector_realization (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot q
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
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  obtain ⟨z,hz,hbar⟩ := L.localEtaleResidualReflectionVector_unit_lift D (O := O) i v hQv
  let t := L.localEtaleReflectionPoint D i z hz
  let p := L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero t
  let g := AffineEtaleReduction.affineMap σ ≫ AffineEtaleReduction.affineMap (L.localEtaleResidueEvaluation D m p)
  refine ⟨g,?_,?_⟩
  · apply (L.residualProductIsLimit D).hom_ext
    intro ⟨j⟩
    change (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
      (L.residualSymmetryPoint D i (AlgebraicClosure κ) w hw ≫ L.residualSupportedFactor D i) ≫ L.residualProductProjection D j
    simp only [Category.assoc]
    rw [L.residualSupportedFactor_projection]
    by_cases hji : j = i
    · subst j
      rw [L.residualSupportedFactorLeg_own D i,Category.comp_id]
      change AffineEtaleReduction.affineMap σ ≫ (L.localEtaleResidualProductPoint D m hm p ≫ L.residualProductProjection D i) = _
      rw [L.localEtaleResidualProductReflection_own D i m hm z hz]
      rw [L.localEtaleResidualSymmetryPoint_eq_independent D i z hz]
      change AffineEtaleReduction.affineMap σ ≫ AffineEtaleReduction.affineMap
        (QuadraticOrthogonal.reducedSymmetryCoordinates (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (L.localEtaleResidualReflectionVector D i z) (L.localEtaleResidualReflectionVector_ne_zero D i z hz)) = _
      rw [← AffineEtaleReduction.affineMap_comp,QuadraticOrthogonal.reducedSymmetryCoordinates_natural]
      have hvec : ScalarExtension.map σ (L.localEtaleResidualReflectionVector D i z) = w := by rw [hbar,hv]
      simp only [residualSymmetryPoint,hvec]
      rfl
    · letI := L.residualModule D j
      letI := L.residualModule_tower D j
      letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
      have hleg : L.residualSupportedFactorLeg D i j = 1 := by simp [residualSupportedFactorLeg,Ne.symm hji]
      rw [hleg,MonObj.comp_one]
      change AffineEtaleReduction.affineMap σ ≫ (L.localEtaleResidualProductPoint D m hm p ≫ L.residualProductProjection D j) = 1
      have hother := L.localEtaleResidualProductReflection_other_unit D m hm i j hji z hz
      exact (congrArg (fun q : AffineEtaleReduction.affine (A := κ) (ResidueField O) ⟶
        Over.mk (L.residualReducedQuadraticProjection D j) => AffineEtaleReduction.affineMap σ ≫ q) hother).trans
          (MonObj.comp_one _)
  · have hg : g = L.smoothClosurePoint D m O
        (smoothClosureScalarMap D O σ (D.localEtaleResidueReduction (O := O))) p :=
      L.smoothClosurePoint_scalar D m O σ (D.localEtaleResidueReduction (O := O)) p
    rw [hg]
    exact L.smoothClosureReflection_component D m O hm i hi _ t

end LocalDensityMass.BasedLattice
