import LocalDensityMass.Geometry.Kernel.SchemeKernel.UnramifiedQuadraticKernel
import LocalDensityMass.Foundations.OrthogonalGroups.PointIsometryBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.UnramifiedReflectionBasic
import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroupBasic

/-! Residual reductions of same integral points over
unramified O, with canonical quotients and all reflection levels.
These point homs are not yet special-fibre scheme morphisms phi_j. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The inverse-matrix group maps to Q-isometries, preserving all values. -/
def originalPointOrthogonalHom : NaiveOrthogonal.Point L.gram A →* L.integralOrthogonalGroup where
  toFun g := ⟨(L.originalPointIsometry g).toLinearEquiv, (L.originalPointIsometry g).map_app⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change L.originalPointIsometry 1 x = x
    rw [L.originalPointIsometry_apply, NaiveOrthogonal.Point.one_matrix, Matrix.one_mulVec]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change L.originalPointIsometry (g*h) x = L.originalPointIsometry g (L.originalPointIsometry h x)
    simp only [L.originalPointIsometry_apply, NaiveOrthogonal.Point.mul_matrix, Matrix.mulVec_mulVec]

/-- Same unary point becomes the integral reflection element. -/
theorem originalPointOrthogonalHom_reflection {κ : Type u} [IsDiscreteValuationRing A]
    [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
    (i : ℕ) (v : L.normLattice D.uniformizer i) (hv : IsUnit (L.integralQValue D.uniformizer i v)) :
    L.originalPointOrthogonalHom (L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero v hv) =
      L.integralReflectionElement D i v hv := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change L.originalPointIsometry _ x = L.reflectionLinear D.uniformizer i D.uniformizer_irreducible.ne_zero v hv x
  rw [L.originalPointIsometry_apply, L.integralReflectionNaivePoint_apply]

variable {κ O : Type u} [IsDiscreteValuationRing A]
    [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

/-- Entire receiving matrix points reduce on canonical residual quotients. -/
def localEtalePointResidualHom (j : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    NaiveOrthogonal.Point L.gram O →*
      (L.localEtaleLattice (O := O)).residualOrthogonalGroup (D.localEtaleBase O) j := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  let native := L.localEtaleLattice (O := O)
  exact ((native.residualOrthogonalHom (D.localEtaleBase O) j).comp native.originalPointOrthogonalHom).comp
    (L.localEtalePointEquiv (O := O)).toMonoidHom

variable [IsAdicComplete (maximalIdeal A) A]

/-- Point reduction hom, using the same entire eq2a isometry equivalence. -/
def localEtaleSourceResidualHom (m j : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    (AffineEtaleReduction.affine (A := A) O ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) →*
        (L.localEtaleLattice (O := O)).residualOrthogonalGroup (D.localEtaleBase O) j := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Smooth (AffineEtaleReduction.affine (A := A) O).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  exact (L.localEtalePointResidualHom D (O := O) j).comp
    ((L.geometricDilatationSource_smoothPointsMulEquiv D m (AffineEtaleReduction.affine (A := A) O)).trans
      (NaiveOrthogonal.affinePointsMulEquiv L.gram O)).toMonoidHom

/-- All point coordinates return the same receiving residual action. -/
theorem localEtaleSourceResidualHom_lift (m j : ℕ) (g : NaiveOrthogonal.Point L.gram O) :
    L.localEtaleSourceResidualHom D (O := O) m j (L.smoothIsometryPointHom D O m g) =
      L.localEtalePointResidualHom D (O := O) j g := by
  letI : Smooth (AffineEtaleReduction.affine (A := A) O).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  change L.localEtalePointResidualHom D (O := O) j
    (((L.geometricDilatationSource_smoothPointsMulEquiv D m (AffineEtaleReduction.affine (A := A) O)).trans
      (NaiveOrthogonal.affinePointsMulEquiv L.gram O))
      (((L.geometricDilatationSource_smoothPointsMulEquiv D m (AffineEtaleReduction.affine (A := A) O)).trans
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O)).symm g)) = _
  rw [MulEquiv.apply_symm_apply]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The same tensor reflection reduces to the reflection at every level. -/
theorem localEtalePointResidualHom_reflection (i j : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    ∀ (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue (algebraMap A O D.uniformizer) i v)),
    L.localEtalePointResidualHom D (O := O) j
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv)) =
      ((L.localEtaleLattice (O := O)).residualOrthogonalHom (D.localEtaleBase O) j)
        ((L.localEtaleLattice (O := O)).integralReflectionElement (D.localEtaleBase O) i v hv) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  intro v hv
  rw [← L.localEtale_integralReflection D i v hv]
  let native := L.localEtaleLattice (O := O)
  change (native.residualOrthogonalHom (D.localEtaleBase O) j)
    (native.originalPointOrthogonalHom ((L.localEtalePointEquiv (O := O))
      ((L.localEtalePointEquiv (O := O)).symm _))) = _
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (native.residualOrthogonalHom (D.localEtaleBase O) j)
    (native.originalPointOrthogonalHom_reflection (D.localEtaleBase O) i v hv)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- All other canonical quotients are fixed by the reflected point. -/
theorem localEtalePointResidualHom_reflection_other (i j : ℕ) (hji : j ≠ i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    ∀ (v : (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) i)
      (hv : IsUnit ((L.localEtaleLattice (O := O)).integralQValue (algebraMap A O D.uniformizer) i v))
      (z : (L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) j),
    (L.localEtalePointResidualHom D (O := O) j
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv))).val z = z := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  intro v hv z
  rw [L.localEtalePointResidualHom_reflection D i j v hv]
  exact (L.localEtaleLattice (O := O)).integralReflection_residual_other (D := D.localEtaleBase O) i v hv j hji z

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The quotient has exactly the source characteristic-two symmetry formula. -/
theorem localEtalePointResidualHom_reflection_own (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    let native := L.localEtaleLattice (O := O)
    let dn := D.localEtaleBase O
    letI := native.residualModule dn i
    ∀ (v : native.normLattice dn.uniformizer i) (hv : IsUnit (native.integralQValue dn.uniformizer i v))
      (z : native.Residual dn i),
    (L.localEtalePointResidualHom D (O := O) i
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleReflectionPoint D i v hv))).val z =
      z + (QuadraticMap.polar (native.residualQuadratic dn i) z (Submodule.Quotient.mk v) /
        native.residualQuadratic dn i (Submodule.Quotient.mk v)) • Submodule.Quotient.mk v := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  intro native dn
  letI := native.residualModule dn i
  intro v hv z
  rw [L.localEtalePointResidualHom_reflection D i i v hv]
  exact native.integralReflection_residual_own (D := dn) i v hv z
end LocalDensityMass.BasedLattice
