import LocalDensityMass.Geometry.Residual.SymplecticNormalFixedSpace
import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower
import LocalDensityMass.Geometry.Residual.LinearAlgebraOddSymplecticComparison

/-! Odd residual factors kill normal images of unitriangular
groups. Whole base-field scheme maps are detected through reduced sources.
The identity-component/product/reductivity bridges remain separate obligations. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (ho : Odd (L.residualDimension D i))

local instance oddNormalReducedGroup : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance oddNormalReducedAffine : IsAffine (Over.mk (L.residualReducedQuadraticProjection D i)).left :=
  inferInstanceAs (IsAffine (Spec _))

variable (E : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

include ho

/-- Same odd reduced H_i has no nontrivial normal image of a reduced affine finite-type unitriangular group. All component, quotient polar,
nondegeneracy, generation and faithful-detection inputs are constructed from
the lattice. Only the ordinary test group/map/normality are received. -/
theorem residualReducedOdd_unitriangular_normal_morphism_eq_one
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
  obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let B := Quadratic.quotientPolar Q r hr
  let α := GroupSchemeKernel.pointHom f X
  let β := L.residualReducedOddPolarHom D i ho r hQr hr
  let ρ := β.comp α
  have hρ : ρ.range.Normal := by
    change (β.comp α).range.Normal
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map hnormal β (L.residualReducedOddPolarHom_surjective D i ho r hQr hr)
  letI := hρ
  have hp : ∀ p, ρ p = 1 := Quadratic.symplectic_normal_image_eq_one B
    (Quadratic.quotientPolar_isAlt Q r hr) E ρ
    (SchemeLinear.points_isTwoGroup_of_unitriangular E hE X)
    (Quadratic.quotientPolar_nondegenerate Q r hr (L.residualPolarKernel_eq_line D i ho r hQr hr))
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  have hα : α p = 1 := (L.residualReducedOddPolarHom_injective D i ho r hQr hr)
    ((hp p).trans (map_one β).symm)
  exact hα.trans (MonObj.comp_one p).symm

/-- Whole base-field triviality retains every receiving scheme, including
nonreduced tests. No geometric-point equality is substituted for a scheme map. -/
theorem residualReducedOdd_unitriangular_normal_allScheme
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ E) : p ≫ f = 1 := by
  rw [L.residualReducedOdd_unitriangular_normal_morphism_eq_one D i ho E hE f hnormal,
    MonObj.comp_one]

/-- In particular, a normal closed subgroup with such an embedding is
the trivial whole subgroup, as detected on every scheme test. -/
theorem residualReducedOdd_unitriangular_normal_subgroup_points
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f] [Mono f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ E) : p = 1 := by
  apply (cancel_mono f).mp
  rw [L.residualReducedOdd_unitriangular_normal_allScheme D i ho E hE f hnormal X p,
    MonObj.one_comp]

/-- The subgroup is isomorphic to the unit scheme over residue field;
its inverse is the group unit, not a geometric-point inverse. -/
def residualReducedOdd_unitriangular_normal_subgroup_iso
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f] [Mono f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) :
    E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) where
  hom := CartesianMonoidalCategory.toUnit E
  inv := η[E]
  hom_inv_id := by
    have h := L.residualReducedOdd_unitriangular_normal_subgroup_points D i ho E hE f hnormal E (𝟙 E)
    exact h.symm
  inv_hom_id := Subsingleton.elim _ _

omit [LocallyOfFiniteType E.hom] [IsReduced E.left] in
/-- Ordinary affine Smooth test groups supply their finite-type and
reducedness hypotheses. No reducedness certificate is received. -/
theorem residualReducedOdd_smooth_unitriangular_normal_morphism_eq_one [Smooth E.hom]
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (f : E ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) [IsMonHom f]
    (hnormal : (GroupSchemeKernel.pointHom f
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal) : f = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact L.residualReducedOdd_unitriangular_normal_morphism_eq_one D i ho E hE f hnormal

end LocalDensityMass.BasedLattice
