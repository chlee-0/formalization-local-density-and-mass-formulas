import LocalDensityMass.Foundations.OrthogonalGroups.LinearAlgebraEvenQuadraticGeneration
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedFullPointCoordinates
import LocalDensityMass.Geometry.Residual.OddResidualImage
import LocalDensityMass.Foundations.GroupSchemes.SupportedGeneratedRange

/-! Same product phi is surjective on algebraic closed receiving field
points, from exact supported even/odd generators and intrinsic finite support. -/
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

/-- Every even-supported target, including zero-dimensional factors, has an
source preimage. Generation and full reduced-point detection are derived. -/
theorem geometricEvenSupported_mem_range (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (he : Even (L.residualDimension D i)) :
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
  let X := AffineEtaleReduction.affine (A := κ) K
  let φ := L.residualProductPointHom D m hm X
  let e := L.residualProductPointsMulEquiv D X
  let τ := L.residualReducedFullPointHom D (K := K) i
  let s := {p : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K |
    ∃ (v : K ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0),
      p = QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv}
  have hs : Subgroup.closure s = ⊤ := L.residualEvenSymmetry_generation D i he
  intro z hz
  apply SupportedGroup.supported_mem_range_of_generators φ e i τ
    (L.residualReducedFullPointHom_injective D i) s hs _ z hz
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨g,hg,hother⟩ := L.geometricResidualSymmetry_preimage D i m hm v hv
  refine ⟨g,?_,?_⟩
  · exact (congrArg τ hg).trans (L.residualReducedFullPointHom_symmetry D i v hv)
  · intro j hj
    exact (hother j hj).trans (L.residualReducedPointCoordinates_one D (K := K) j)

/-- Parity cases cover all indices, retaining zero and missing factors. -/
theorem geometricResidualSupported_mem_range (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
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
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · exact L.geometricEvenSupported_mem_range D i m hm he
  · exact L.geometricOddSupported_mem_range D i m hm ho

/-- Same phi is surjective on geometric field points, with mixed
parities and empty support. Finite assembly uses ordered multiplication. -/
theorem geometricResidualProduct_surjective (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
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
  let X := AffineEtaleReduction.affine (A := κ) K
  let φ := L.residualProductPointHom D m hm X
  let e := L.residualProductPointsMulEquiv D X
  intro z
  refine SupportedGroup.finite_supported_mem_range φ e (L.residualIndices D) ?_ z ?_
  · intro i _ t ht
    exact L.geometricResidualSupported_mem_range D i m hm t ht
  · intro j hj
    letI := L.residualReducedQuadraticTest_subsingleton D j hj X
    exact Subsingleton.elim _ _

/-- Every geometric product target has a same point,
with all projection equalities and both arrays retained. -/
theorem geometricResidualProduct_preimage (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := L.residualProductGroup D
    letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
      fun j => L.residualReducedQuadraticGroup D j
    ∀ z : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D,
      ∃ g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m,
        g ≫ L.residualProductMap D m hm = z ∧
        ∀ j, (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
          z ≫ L.residualProductProjection D j := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  intro z
  obtain ⟨g,hg⟩ := L.geometricResidualProduct_surjective D m hm z
  exact ⟨g,hg,fun j => congrArg (fun p => p ≫ L.residualProductProjection D j) hg⟩

end LocalDensityMass.BasedLattice
