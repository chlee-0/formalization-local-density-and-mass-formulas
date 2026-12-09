import LocalDensityMass.Foundations.GroupSchemes.SupportedGroupRange
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedOddTransvectionCoordinates
import LocalDensityMass.Geometry.Residual.GeometricResidualSymmetryImage

/-! Every same product point supported at an odd factor lies in the
source phi range. All other factor values stay the identity. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K]
  [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

omit [IsAlgClosed K] in
/-- A shifted symmetry gives a source preimage with exact reduced
quotient value and all other identities. -/
theorem geometricOddShifted_preimage (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (v : K ⊗[κ] L.Residual D i) (a c : K) (_hc : c ≠ 0)
      (_hshift : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v+a•r) = c⁻¹),
      ∃ g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m,
        L.residualReducedOddPolarHom D i ho r hQr hr
          ((g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i) =
          Quadratic.polarTransvection (Quadratic.quotientPolar
            (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr)
            (Quadratic.quotientPolar_isAlt _ r hr) ((Quadratic.radicalLine (K := K) r).mkQ v) c ∧
        ∀ j, j ≠ i → (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  intro r hQr hr v a c hc hshift
  have hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v+a•r) ≠ 0 :=
    hshift.symm ▸ inv_ne_zero hc
  obtain ⟨g,hg,hother⟩ := L.geometricResidualSymmetry_preimage D (K := K) i m hm (v+a•r) hw
  refine ⟨g,?_,?_⟩
  · exact (congrArg (L.residualReducedOddPolarHom D i ho r hQr hr) hg).trans
      (L.residualReducedOddPolarHom_symmetry_shift D i ho r hQr hr v a c hc hshift)
  · intro j hj
    exact (hother j hj).trans (L.residualReducedPointCoordinates_one D (K := K) j)

/-- Lift of each quotient generator with all other factors one. The normalized vector is explicit here; public range proof derives it. -/
theorem geometricOddPolarGenerator_lift (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (u : (K ⊗[κ] L.Residual D i) ⧸ Quadratic.radicalLine (K := K) r) (c : K),
      ∃ g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m,
        L.residualReducedOddPolarHom D i ho r hQr hr
          ((g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i) =
          Quadratic.polarTransvection (Quadratic.quotientPolar
            (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr)
            (Quadratic.quotientPolar_isAlt _ r hr) u c ∧
        ∀ j, j ≠ i → (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  intro r hQr hr u c
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let τ := L.residualReducedOddPolarHom D i ho r hQr hr
  by_cases hc : c = 0
  · subst c
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    let X := AffineEtaleReduction.affine (A := κ) K
    let φ := L.residualProductPointHom D m hm X
    let e := L.residualProductPointsMulEquiv D X
    refine ⟨1,?_,?_⟩
    · change τ (e (φ 1) i) = _
      rw [φ.map_one,e.map_one]
      change τ 1 = _
      rw [τ.map_one]
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      simp [Quadratic.polarTransvection_apply]
    · intro j _
      exact congrFun ((congrArg e φ.map_one).trans e.map_one) j
  · obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (Quadratic.radicalLine (K := K) r) u
    obtain ⟨a,ha,_⟩ := Quadratic.exists_radical_shift Q r v c hr hQr hc
    exact L.geometricOddShifted_preimage D i m hm ho r hQr hr v a c hc ha

/-- Every target point supported at an odd index is in the phi
range. normalized vector and generation are derived, not supplied. -/
theorem geometricOddSupported_mem_range (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D,
      (∀ j, j ≠ i → z ≫ L.residualProductProjection D j = 1) →
      z ∈ (L.residualProductPointHom D m hm
        (AffineEtaleReduction.affine (A := κ) K)).range := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let X := AffineEtaleReduction.affine (A := κ) K
  let φ := L.residualProductPointHom D m hm X
  let e := L.residualProductPointsMulEquiv D X
  obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let B := Quadratic.quotientPolar Q r hr
  have hB : B.IsAlt := Quadratic.quotientPolar_isAlt Q r hr
  have hN : B.Nondegenerate := Quadratic.quotientPolar_nondegenerate Q r hr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)
  let τ := L.residualReducedOddPolarHom D i ho r hQr hr
  have hτ := L.residualReducedOddPolarHom_injective D i ho r hQr hr
  intro z hz
  apply SupportedGroup.supported_mem_range B hB hN φ e i τ hτ _ z hz
  exact L.geometricOddPolarGenerator_lift D i m hm ho r hQr hr

/-- Odd supported target values have source preimages, retaining
every product value and hence both full matrix arrays at every index. -/
theorem geometricOddSupported_preimage (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualProductGroup D
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D,
      (∀ j, j ≠ i → z ≫ L.residualProductProjection D j = 1) →
      ∃ g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m,
        g ≫ L.residualProductMap D m hm = z ∧
        ∀ j, (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
          z ≫ L.residualProductProjection D j := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualProductGroup D
  letI := L.componentResidueGroupObject D m
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  intro z hz
  obtain ⟨g,hg⟩ := L.geometricOddSupported_mem_range D i m hm ho z hz
  exact ⟨g,hg,fun j => congrArg (fun t => t ≫ L.residualProductProjection D j) hg⟩

/-- All odd supported coordinates assemble through the finite residual
support. The target is identity at every non-odd factor, including zero factors. -/
theorem geometricOddCoordinates_mem_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D,
      (∀ j, ¬Odd (L.residualDimension D j) → z ≫ L.residualProductProjection D j = 1) →
      z ∈ (L.residualProductPointHom D m hm
        (AffineEtaleReduction.affine (A := κ) K)).range := by
  classical
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  let X := AffineEtaleReduction.affine (A := κ) K
  let φ := L.residualProductPointHom D m hm X
  let e := L.residualProductPointsMulEquiv D X
  let s := (L.residualIndices D).filter (fun i => Odd (L.residualDimension D i))
  intro z hz
  refine SupportedGroup.finite_supported_mem_range φ e s ?_ z ?_
  · intro i hi t ht
    have ho := (Finset.mem_filter.mp hi).2
    exact L.geometricOddSupported_mem_range D i m hm ho t ht
  · intro j hj
    by_cases ho : Odd (L.residualDimension D j)
    · have hnot : j ∉ L.residualIndices D := by
        intro hmem
        exact hj (Finset.mem_filter.mpr ⟨hmem,ho⟩)
      letI := L.residualReducedQuadraticTest_subsingleton D j hnot X
      exact Subsingleton.elim _ _
    · exact hz j ho

/-- When every active factor is odd, the same phi is
surjective on geometric field points. Missing indices and empty support retained. -/
theorem geometricResidualProduct_surjective_of_active_odd (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : ∀ j ∈ L.residualIndices D, Odd (L.residualDimension D j)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    Function.Surjective (L.residualProductPointHom D m hm
      (AffineEtaleReduction.affine (A := κ) K)) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  intro z
  apply L.geometricOddCoordinates_mem_range D m hm z
  intro j hj
  have hnot : j ∉ L.residualIndices D := fun hmem => hj (ho j hmem)
  letI := L.residualReducedQuadraticTest_subsingleton D j hnot
    (AffineEtaleReduction.affine (A := κ) K)
  exact Subsingleton.elim _ _

end LocalDensityMass.BasedLattice

