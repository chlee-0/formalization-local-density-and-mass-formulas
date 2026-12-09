import LocalDensityMass.Geometry.Residual.ResidualSymmetryLifts
import LocalDensityMass.Manuscript.Section05.ReflectionImages

/-! Every receiving nonsingular residual direction has a source preimage
with its independent eq5a symmetry and all other identity arrays. -/
noncomputable section
open TensorProduct Module IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
/-- Source preimage of every independent receiving residual symmetry,
with exact and all-other scheme coordinates, not a supplied lift. -/
theorem localEtaleResidualSymmetry_preimage (i m : ℕ)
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
    ∀ (w : (ResidueField O) ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) w ≠ 0),
      ∃ g : AffineEtaleReduction.affine (A := κ) (ResidueField O) ⟶ L.componentResidueObject D m,
        (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i =
          AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
            (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw) ∧
        ∀ (j : ℕ) (_hj : j ≠ i),
          letI := L.residualModule D j
          (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
            AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j (ResidueField O) 1) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.residualModule_tower D i
  letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) i
  letI := L.componentResidueRingAlgebra D m
  intro w hw
  obtain ⟨v, hv, hbar⟩ := L.localEtaleResidualReflectionVector_unit_lift D (O := O) i w hw
  subst w
  let p := L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
    (L.localEtaleReflectionPoint D i v hv)
  refine ⟨AffineEtaleReduction.affineMap (L.localEtaleResidueEvaluation D m p), ?_, ?_⟩
  · change L.localEtaleResidualProductPoint D m hm p ≫ L.residualProductProjection D i = _
    rw [L.localEtaleResidualProductReflection_own D i m hm v hv]
    rw [L.localEtaleResidualSymmetryPoint_eq_independent D i v hv]
    rfl
  · intro j hj
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) j
    letI := (L.localEtaleLattice (O := O)).residualModule_tower (D.localEtaleBase O) j
    change L.localEtaleResidualProductPoint D m hm p ≫ L.residualProductProjection D j = _
    exact L.localEtaleResidualProductReflection_other D i j m hm hj v hv

omit [IsAdicComplete (maximalIdeal A) A] in
/-- A target point with one independent nonsingular symmetry and every other
full matrix identity. All projections occur in this definition. -/
def localEtaleSupportedResidualSymmetry :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    (AffineEtaleReduction.affine (A := κ) (ResidueField O) ⟶ L.residualProductTarget D) → Prop := by

  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra

  intro z
  exact ∃ i : ℕ,
    letI := L.residualModule D i
    ∃ (w : (ResidueField O) ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := ResidueField O) (L.residualQuadratic D i) w ≠ 0),
      z ≫ L.residualProductProjection D i =
        AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw) ∧
      ∀ (j : ℕ) (_hj : j ≠ i),
        letI := L.residualModule D j
        z ≫ L.residualProductProjection D j =
          AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j (ResidueField O) 1)

/-- Every target symmetry point lies in the same source image. -/
theorem localEtaleSupportedResidualSymmetry_mem_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    ∀ z : AffineEtaleReduction.affine (A := κ) (ResidueField O) ⟶ L.residualProductTarget D,
      L.localEtaleSupportedResidualSymmetry D z →
        z ∈ (L.residualProductPointHom D m hm
          (AffineEtaleReduction.affine (A := κ) (ResidueField O))).range := by

  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.componentResidueRingAlgebra D m

  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  intro z hz
  obtain ⟨i, w, hw, hzown, hzother⟩ := hz
  letI := L.residualModule D i
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  obtain ⟨g, hgown, hgother⟩ := L.localEtaleResidualSymmetry_preimage D i m hm w hw
  refine ⟨g, ?_⟩
  apply (L.residualProductPointsMulEquiv D
    (AffineEtaleReduction.affine (A := κ) (ResidueField O))).injective
  funext j
  simp only [L.residualProductPointsMulEquiv_apply]
  change (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
    z ≫ L.residualProductProjection D j
  by_cases hj : j = i
  · subst j
    exact hgown.trans hzown.symm
  · letI := L.residualModule D j
    exact (hgother j hj).trans (hzother j hj).symm

/-- Every word in the supported residual symmetries already has an
source preimage. This supplies the symmetry lifts for surjectivity; generation
of the whole geometric target remains a separate theorem. -/
theorem localEtaleSupportedResidualSymmetry_closure_le_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    Subgroup.closure {z | L.localEtaleSupportedResidualSymmetry D (O := O) z} ≤
      (L.residualProductPointHom D m hm
        (AffineEtaleReduction.affine (A := κ) (ResidueField O))).range := by

  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (ResidueField O) := ((algebraMap κ (ResidueField O)).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ (ResidueField O) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A O (ResidueField O) := IsScalarTower.of_algebraMap_eq
    (fun a => D.localEtaleResidueMap_reduction (O := O) a)
  letI := L.componentResidueRingAlgebra D m

  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  apply (Subgroup.closure_le _).mpr
  intro z hz
  exact L.localEtaleSupportedResidualSymmetry_mem_range D m hm z hz

/-- Empty residual support gives surjectivity on every scheme test,
including nonaffine tests and zero global-section rings. -/
theorem residualProductPointHom_surjective_of_empty (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (hempty : L.residualIndices D = ∅) (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    Function.Surjective (L.residualProductPointHom D m hm X) := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  letI : ∀ j : ℕ, Subsingleton (X ⟶ Over.mk (L.residualReducedQuadraticProjection D j)) := by
    intro j
    exact L.residualReducedQuadraticTest_subsingleton D j (by simp [hempty]) X
  letI : Subsingleton (X ⟶ L.residualProductTarget D) :=
    ⟨fun p q => (L.residualProductPointsMulEquiv D X).injective (Subsingleton.elim _ _)⟩
  intro z
  exact ⟨1, Subsingleton.elim _ _⟩
end LocalDensityMass.BasedLattice
