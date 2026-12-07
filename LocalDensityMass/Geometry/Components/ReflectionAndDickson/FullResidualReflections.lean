import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticCompatibility

/-! Full target reflection values of the lift.
Own-index receiving symmetry and all-other identity retain both matrices.
Reduced targets and source scheme group diagrams remain separate. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal
variable {k M T : Type u} [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [CommRing T] [Algebra k T] {r : ℕ}
  (b : Basis (Fin r) k M) (Q : QuadraticForm k M)

/-- Whole action equality determines both full point arrays. -/
theorem point_ext_action (p q : pointGroup b Q T)
    (h : ∀ z, NaiveOrthogonal.linearEquiv 0 (b.baseChange T) p.val z =
      NaiveOrthogonal.linearEquiv 0 (b.baseChange T) q.val z) : p = q := by
  apply (pointsOrthogonalEquiv b Q T).injective
  apply Subtype.ext
  apply LinearEquiv.ext
  exact h
/-- Whole identity action gives the exact identity point and both matrix arrays. -/
theorem point_eq_one_of_action (p : pointGroup b Q T)
    (h : ∀ z, NaiveOrthogonal.linearEquiv 0 (b.baseChange T) p.val z = z) : p = 1 := by
  apply (pointsOrthogonalEquiv b Q T).injective
  rw [(pointsOrthogonalEquiv b Q T).map_one]
  apply Subtype.ext
  apply LinearEquiv.ext
  exact h
end LocalDensityMass.QuadraticOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
/-- The full target point of every supported reflection. -/
def localEtaleReflectionQuadraticPoint (i j m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D j) (L.residualQuadratic D j) (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D j
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
  intro native dn v hv
  exact L.localEtaleQuadraticPoint D j m hm
    (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv))

/-- The whole reflection point retains its old source target evaluation. -/
theorem localEtaleReflectionQuadraticPoint_eq (i j m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.localEtaleReflectionQuadraticPoint D i j m hm v _hv =
      L.localEtaleQuadraticPoint D j m hm
        (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
          (L.localEtaleReflectionPoint D i v _hv)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D j
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
  intro native dn v hv
  rfl

/-- The receiving residue vector is the quotient preimage. -/
def localEtaleResidualReflectionVector (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    native.normLattice dn.uniformizer i → (ResidueField O) ⊗[κ] L.Residual D i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v
  exact (L.localEtaleResidualEquiv D (O := O) i).symm (Submodule.Quotient.mk v)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The symmetry vector is EXACTLY the whole receiving tensor quotient projection. -/
theorem localEtaleResidualReflectionVector_projection (i : ℕ)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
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
    L.localEtaleResidualReflectionVector D i (L.localEtaleNormEquiv D (O := O) i w) =
      L.residueTensorProjection D i (ScalarExtension.map (IsScalarTower.toAlgHom A O (ResidueField O)) w) := by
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
  apply (L.localEtaleResidualEquiv D (O := O) i).injective
  rw [L.localEtaleResidualEquiv_projection]
  exact (L.localEtaleResidualEquiv D (O := O) i).apply_symm_apply _

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Entire receiving quadratic values equal the quotient form. -/
theorem localEtaleResidualQuadratic_apply (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    (L.localEtaleLattice (O := O)).residualQuadratic (D.localEtaleBase O) i
      (L.localEtaleResidualEquiv D (O := O) i z) =
        ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) z := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro z
  exact congrArg (fun Q => Q z) (L.localEtaleResidualEquiv_quadratic D i)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The residue comparison preserves the entire polar polynomial. -/
theorem localEtaleResidualPolar_apply (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    ∀ z w : (ResidueField O) ⊗[κ] L.Residual D i,
    QuadraticMap.polar ((L.localEtaleLattice (O := O)).residualQuadratic (D.localEtaleBase O) i)
      (L.localEtaleResidualEquiv D (O := O) i z) (L.localEtaleResidualEquiv D (O := O) i w) =
        QuadraticMap.polar (ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)) z w := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro z w
  unfold QuadraticMap.polar
  rw [← map_add, L.localEtaleResidualQuadratic_apply, L.localEtaleResidualQuadratic_apply,
    L.localEtaleResidualQuadratic_apply]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- An integral unit norm gives a nonzero receiving normalized quadratic value. -/
theorem localEtaleResidualReflectionVector_ne_zero (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)
      (L.localEtaleResidualReflectionVector D i v) ≠ 0 := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv
  rw [← L.localEtaleResidualQuadratic_apply]
  change native.residualQuadratic dn i
    ((L.localEtaleResidualEquiv D (O := O) i) ((L.localEtaleResidualEquiv D (O := O) i).symm (Submodule.Quotient.mk v))) ≠ 0
  rw [LinearEquiv.apply_symm_apply]
  rw [native.residualQuadratic_mk]
  exact (hv.map dn.reduction).ne_zero

/-- Independently constructed receiving symmetry isometry, retaining the full quadratic form. -/
def localEtaleResidualSymmetryIsometry (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    (ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)).IsometryEquiv
      (ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv
  let E := L.localEtaleResidualEquiv D (O := O) i
  let p := L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
    (L.localEtaleReflectionPoint D i v hv)
  let g := L.localEtalePointResidualHom D (O := O) i p
  refine { toLinearEquiv := E ≪≫ₗ g.val ≪≫ₗ E.symm, map_app' := ?_ }
  intro z
  rw [← L.localEtaleResidualQuadratic_apply, ← L.localEtaleResidualQuadratic_apply]
  change native.residualQuadratic dn i (E (E.symm (g.val (E z)))) = native.residualQuadratic dn i (E z)
  rw [E.apply_symm_apply]
  exact g.property (E z)

/-- The receiving symmetry is a full quadratic point with both matrices. -/
def localEtaleResidualSymmetryPoint (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (ResidueField O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv
  exact QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (L.localEtaleResidualSymmetryIsometry D i v hv)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Every receiving vector has the characteristic-two symmetry formula. -/
theorem localEtaleResidualSymmetryIsometry_apply (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    L.localEtaleResidualSymmetryIsometry D i v _hv z =
      z + (QuadraticMap.polar (ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i))
        z (L.localEtaleResidualReflectionVector D i v) /
        ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i)
          (L.localEtaleResidualReflectionVector D i v)) • L.localEtaleResidualReflectionVector D i v := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv z
  let E := L.localEtaleResidualEquiv D (O := O) i
  let b := L.localEtaleResidualReflectionVector D i v
  have hb : E b = Submodule.Quotient.mk v := E.apply_symm_apply _
  apply E.injective
  change E (E.symm ((L.localEtalePointResidualHom D i
    (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.localEtaleReflectionPoint D i v hv))).val (E z))) = E (z + _ • b)
  rw [E.apply_symm_apply, L.localEtalePointResidualHom_reflection_own,
    map_add, map_smul, ← L.localEtaleResidualPolar_apply D i z b,
    ← L.localEtaleResidualQuadratic_apply D i b, hb]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Both symmetry point arrays recover that exact receiving formula. -/
theorem localEtaleResidualSymmetryPoint_action (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange (ResidueField O))
      (L.localEtaleResidualSymmetryPoint D i v _hv).val z =
        L.localEtaleResidualSymmetryIsometry D i v _hv z := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv z
  exact congrArg (fun e => e z) (QuadraticOrthogonal.isometryPoint_linear
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (L.localEtaleResidualSymmetryIsometry D i v hv))

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The receiving symmetry has its whole quotient action. -/
theorem localEtaleResidualSymmetryIsometry_eq_symmetry (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    ∀ z : (ResidueField O) ⊗[κ] L.Residual D i,
    L.localEtaleResidualEquiv D (O := O) i (L.localEtaleResidualSymmetryIsometry D i v _hv z) =
      (L.localEtalePointResidualHom D i
        (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
          (L.localEtaleReflectionPoint D i v _hv))).val (L.localEtaleResidualEquiv D (O := O) i z) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  intro native dn v hv z
  exact (L.localEtaleResidualEquiv D (O := O) i).apply_symm_apply _

/-- The own-index full target point of the same reflection is its receiving symmetry point. -/
theorem localEtaleReflectionQuadraticPoint_own (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.localEtaleReflectionQuadraticPoint D i i m hm v _hv =
      L.localEtaleResidualSymmetryPoint D i v _hv := by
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
  intro native dn v hv
  rw [L.localEtaleReflectionQuadraticPoint_eq]
  let p := L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
    (L.localEtaleReflectionPoint D i v hv)
  apply QuadraticOrthogonal.point_ext_action (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  intro z
  let E := L.localEtaleResidualEquiv D (O := O) i
  apply E.injective
  rw [L.localEtaleResidualSymmetryPoint_action]
  have h := L.localEtaleQuadraticCoordinates_action D i m hm p z
  with_reducible exact h.trans (L.localEtaleResidualSymmetryIsometry_eq_symmetry D i v hv z).symm

/-- At every other index the full target reflection is exactly the identity point, including both arrays. -/
theorem localEtaleReflectionQuadraticPoint_other (i j m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (hji : j ≠ i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    ∀ (v : native.normLattice dn.uniformizer i) (_hv : IsUnit (native.integralQValue dn.uniformizer i v)),
    L.localEtaleReflectionQuadraticPoint D i j m hm v _hv = 1 := by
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
  rw [L.localEtaleReflectionQuadraticPoint_eq]
  let p := L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
    (L.localEtaleReflectionPoint D i v hv)
  apply QuadraticOrthogonal.point_eq_one_of_action (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
  intro z
  let E := L.localEtaleResidualEquiv D (O := O) j
  apply E.injective
  have h := L.localEtaleQuadraticCoordinates_action D j m hm p z
  have hn := L.localEtalePointResidualHom_reflection_other D i j hji v hv (E z)
  with_reducible exact h.trans hn

end LocalDensityMass.BasedLattice
