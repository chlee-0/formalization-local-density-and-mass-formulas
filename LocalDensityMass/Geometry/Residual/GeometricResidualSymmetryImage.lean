import LocalDensityMass.Foundations.FlatDescent.GeometricTensorVectorRealization
import LocalDensityMass.Geometry.Residual.ResidualSymmetryImage

/-! Exact source preimages of supported residual symmetries over every
algebraic receiving field, through constructed finite étale scalars. -/
noncomputable section
open TensorProduct Module IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same source phi preimage of every algebraic residual symmetry, with every
other target the identity and all full matrix coordinates retained. -/
theorem geometricResidualSymmetry_preimage (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (w : K ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) w ≠ 0),
      ∃ g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m,
        (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i =
          AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
            (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw) ∧
        ∀ (j : ℕ) (_hj : j ≠ i),
          letI := L.residualModule D j
          (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
            AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j K 1) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro w hw
  obtain ⟨p, hp, hf, he, hl, σ, v, hv, hQv⟩ :=
    D.geometricTensorVector_realization (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw
  letI := hf
  letI := he
  letI := hl
  let O := AdjoinRoot p
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := (L.localEtaleLattice (O := O)).residualModule (D.localEtaleBase O) i
  obtain ⟨g, hgown, hgother⟩ := L.localEtaleResidualSymmetry_preimage D (O := O) i m hm v hQv
  subst w
  refine ⟨AffineEtaleReduction.affineMap σ ≫ g, ?_, ?_⟩
  · simp only [Category.assoc] at hgown ⊢
    rw [hgown]
    exact (AffineEtaleReduction.affineMap_comp
      (QuadraticOrthogonal.reducedSymmetryCoordinates
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hQv) σ).symm.trans
      (congrArg AffineEtaleReduction.affineMap
        (QuadraticOrthogonal.reducedSymmetryCoordinates_natural
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ v hQv))
  · intro j hj
    letI := L.residualModule D j
    have h := hgother j hj
    simp only [Category.assoc] at h ⊢
    rw [h]
    let c : L.residualReducedQuadraticRing D j →ₐ[κ] ResidueField O :=
      L.residualReducedQuadraticPointCoordinates D j (ResidueField O) 1
    let cK : L.residualReducedQuadraticRing D j →ₐ[κ] K :=
      L.residualReducedQuadraticPointCoordinates D j K 1
    set_option maxRecDepth 1024 in
    exact by
      have hc : σ.comp c = cK := by
        dsimp only [c, cK, residualReducedQuadraticPointCoordinates, residualReducedQuadraticPointsEquiv,
          Equiv.trans, Equiv.symm, ReducedCoordinates.testsEquiv]
        exact QuadraticOrthogonal.identityReducedCoordinates_natural
          (L.residualQuadraticBasis D j) (L.residualQuadratic D j) σ
      have hcomp := AffineEtaleReduction.affineMap_comp c σ
      have hcmap := congrArg (fun f : L.residualReducedQuadraticRing D j →ₐ[κ] K =>
        AffineEtaleReduction.affineMap (A := κ) f) hc
      exact hcomp.symm.trans hcmap

omit [IsAdicComplete (maximalIdeal A) A] [Algebra.IsAlgebraic κ K] in
/-- A target point with one independent symmetry and all other full
identities; receiving fields need not be finite or algebraic for this predicate. -/
def geometricSupportedResidualSymmetry :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D) → Prop := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  intro z
  exact ∃ i : ℕ,
    letI := L.residualModule D i
    ∃ (w : K ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) w ≠ 0),
      z ≫ L.residualProductProjection D i =
        AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) w hw) ∧
      ∀ (j : ℕ) (_hj : j ≠ i),
        letI := L.residualModule D j
        z ≫ L.residualProductProjection D j =
          AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j K 1)

/-- Every supported symmetry over an algebraic receiving field lies in the
same point-hom range, without a generation assumption. -/
theorem geometricSupportedResidualSymmetry_mem_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    ∀ z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D,
      L.geometricSupportedResidualSymmetry D z →
        z ∈ (L.residualProductPointHom D m hm
          (AffineEtaleReduction.affine (A := κ) K)).range := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  intro z hz
  obtain ⟨i, w, hw, hzown, hzother⟩ := hz
  letI := L.residualModule D i
  obtain ⟨g, hgown, hgother⟩ := L.geometricResidualSymmetry_preimage D i m hm w hw
  refine ⟨g, ?_⟩
  apply (L.residualProductPointsMulEquiv D (AffineEtaleReduction.affine (A := κ) K)).injective
  funext j
  simp only [L.residualProductPointsMulEquiv_apply]
  change (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
    z ≫ L.residualProductProjection D j
  by_cases hj : j = i
  · subst j
    exact hgown.trans hzown.symm
  · letI := L.residualModule D j
    exact (hgother j hj).trans (hzother j hj).symm

/-- Every geometric supported symmetry word has an source
preimage. Generation of the entire target is still a separate obligation. -/
theorem geometricSupportedResidualSymmetry_closure_le_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    Subgroup.closure {z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D |
      L.geometricSupportedResidualSymmetry D z} ≤
      (L.residualProductPointHom D m hm (AffineEtaleReduction.affine (A := κ) K)).range := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  apply (Subgroup.closure_le _).mpr
  intro z hz
  exact L.geometricSupportedResidualSymmetry_mem_range D m hm z hz

end LocalDensityMass.BasedLattice
