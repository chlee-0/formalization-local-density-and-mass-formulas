import LocalDensityMass.Foundations.OrthogonalGroups.EvenOrthogonalNormalFixedSpace
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedFullPointCoordinates
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower

/-! Regular even residual factors exclude normal unitriangular images.
Normality is in the full factor. The H0 identity-factor comparison is not assumed
or asserted. The underlying linear criterion needs only even-symmetry actors. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance evenNormalReducedGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance evenNormalReducedAffine (i : ℕ) : IsAffine (Over.mk (L.residualReducedQuadraticProjection D i)).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Same reduced factor's field points recover the entire
scalar quadratic isometry group, with both inverse arrays retained. -/
def residualReducedOrthogonalMulEquiv (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) ≃*
      Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  exact (L.residualReducedFullPointMulEquiv D (K := K) i).trans
    (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K)

variable (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

/-- Even regular form supplies all polar nondegeneracy, scalar groups and geometric fixed vectors internally. Ordinary full-factor
normality suffices for whole residue field triviality. No rank-two
irreducibility, reductivity or radical certificate is received. -/
theorem residualReducedEven_unitriangular_normal_morphism_eq_one
    (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  let K := AlgebraicClosure κ
  let X := AffineEtaleReduction.affine (A := κ) K
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let α := GroupSchemeKernel.pointHom f X
  let e := L.residualReducedOrthogonalMulEquiv D i K
  let ρ := e.toMonoidHom.comp α
  have hr : ρ.range.Normal := by
    change (e.toMonoidHom.comp α).range.Normal
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map hnormal e.toMonoidHom e.surjective
  have hp := Quadratic.orthogonal_even_normal_image_eq_one Q E ρ
    (SchemeLinear.points_isTwoGroup_of_unitriangular E hE X)
    (L.residualEvenPolar_nondegenerate D (K := K) i he)
    (fun g _ x hx => hr.conj_mem x hx g)
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  have hα : α p = 1 := e.injective ((hp p).trans e.map_one.symm)
  exact hα.trans (MonObj.comp_one p).symm

/-- Whole base-equality retains every scheme test, including
nonreduced ones. No arbitrary-test point-surjectivity is used. -/
theorem residualReducedEven_unitriangular_normal_allScheme
    (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ E) : p ≫ f = 1 := by
  rw [L.residualReducedEven_unitriangular_normal_morphism_eq_one D E i he hE f hnormal,
    MonObj.comp_one]

/-- A mono subgroup has its unit as inverse to the structure
map to the unit scheme. This is stronger than geometric-point triviality. -/
def residualReducedEven_unitriangular_normal_subgroup_iso
    (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f] [Mono f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) where
  hom := CartesianMonoidalCategory.toUnit E
  inv := η[E]
  hom_inv_id := by
    apply (cancel_mono f).mp
    have ht := L.residualReducedEven_unitriangular_normal_morphism_eq_one D E i he hE f hnormal
    rw [ht,MonObj.comp_one,Category.id_comp]
  inv_hom_id := Subsingleton.elim _ _

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Smooth ordinary affine test groups construct their finite-type and
reduced geometry. Full-factor normality remains explicit. -/
theorem residualReducedEven_smooth_unitriangular_normal_morphism_eq_one [Smooth E.hom]
    (i : ℕ) (he : Even (L.residualDimension D i))
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualReducedEven_unitriangular_normal_morphism_eq_one D E i he hE f hnormal

end LocalDensityMass.BasedLattice
