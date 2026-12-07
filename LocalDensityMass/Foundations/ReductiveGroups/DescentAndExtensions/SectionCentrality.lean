import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ReferenceTorusCentrality
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! # The reference section is central on `K`-points (background for Milne 17.61(a))

Setting: `GQ = affine (L ⧸ J)` with `centralizerHopfIdeal π ≤ J`, `θ : L → K[Y]` surjective with
`ker θ = ker π`, and `σ : affine K[Y] ⟶ GQ` with `affineMap θ = σ ≫ inclusion L J`.

* `inclusionPoints_injective`: the point map of `inclusion L J` on `K`-points is injective.
* `inclusion_point_mem`: every `K`-point of `GQ` gives a `K`-point of `V(J)` in `L`.
* `affineMap_point`: the point of `z ≫ affineMap θ` is `mapDomain θ` of the point of `z`.
* `section_commute`: every `z ≫ σ` commutes with every `K`-point `x` of `GQ` (Spec group).

No characteristic, no algebraic closure, no Borel torus comparison bundle. -/

noncomputable section

open CategoryTheory AlgebraicGeometry WithConv TauCeti
open scoped CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SectionCentrality

open BorelTorusComparison ReferenceTorusCentrality

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

/-- `coordinates` of a composite with `affineMap f`. -/
theorem coordinates_comp_affineMap {K : Type u} [Field K] {T U V : Type u} [CommRing T] [CommRing U]
    [CommRing V] [Algebra K T] [Algebra K U] [Algebra K V] (x : affine (A := K) T ⟶ affine (A := K) U)
    (f : V →ₐ[K] U) : coordinates V (x ≫ affineMap f) = (coordinates U x).comp f := by
  conv_lhs => rw [← affineMap_coordinates U x]
  rw [← affineMap_comp, coordinates_affineMap]

/-- The inclusion `affine (L ⧸ J) ⟶ affine L` as a group map. -/
local instance sectionInclusionMonHom {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
    (J : HopfIdeal K L) : IsMonHom (BorelQuotientGeometry.inclusion L J) :=
  BorelQuotientGeometry.inclusion_isMonHom L J

section Points

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) (J : HopfIdeal K L)

/-- The point map of the inclusion on `K`-points is injective. -/
theorem inclusionPoints_injective :
    Function.Injective (GroupSchemeKernel.pointHom (BorelQuotientGeometry.inclusion L J)
      (affine (A := K) K)) := by
  intro a b h
  haveI := BorelQuotientGeometry.inclusion_mono L J
  exact (cancel_mono (BorelQuotientGeometry.inclusion L J)).mp h

/-- Every `K`-point of `affine (L ⧸ J)` gives a `K`-point of `V(J)` in `L`. -/
theorem inclusion_point_mem
    (x : affine (A := K) K ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J)) :
    (pointsEquiv L K).symm (x ≫ BorelQuotientGeometry.inclusion L J) ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) J (CommAlgCat.of K K) := by
  rw [pointsEquiv_symm, mem_points_iff_le_ker]
  intro y hy
  rw [RingHom.mem_ker, ofConv_toConv, BorelQuotientGeometry.inclusion, coordinates_comp_affineMap,
    AlgHom.comp_apply]
  have h0 : BorelQuotientGeometry.quotientMap L J y = 0 := by
    change (_root_.CommHopfAlgCat.mkQuotient L.obj J).hom y = 0
    rw [_root_.CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  rw [h0, map_zero]

/-- The point of `z ≫ affineMap θ` is `mapDomain θ` of the point of `z`. -/
theorem affineMap_point {Y : Type} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y)
    (z : affine (A := K) K ⟶ affine (A := K) (MonoidAlgebra K Y)) :
    (pointsEquiv L K).symm (z ≫ affineMap (θ : L →ₐ[K] MonoidAlgebra K Y)) =
      BialgHom.mapDomain θ ((pointsEquiv (MonoidAlgebra K Y) K).symm z) := by
  rw [pointsEquiv_symm, pointsEquiv_symm, coordinates_comp_affineMap, BialgHom.mapDomain_apply,
    ofConv_toConv]

end Points

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
  (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

/-- **The reference section is central on `K`-points**: if `affineMap θ = σ ≫ inclusion L J` and
`ker θ = ker π` (with `centralizerHopfIdeal π ≤ J`), every `z ≫ σ` commutes with every `K`-point of
`affine (L ⧸ J)`. -/
theorem section_commute {J : HopfIdeal K L} (hIJ : BialgHom.centralizerHopfIdeal π ≤ J)
    {Y : Type} [CommGroup Y] (θ : L →ₐc[K] MonoidAlgebra K Y) (hθ : Function.Surjective θ)
    (hker : HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.kerOfSurjective π hπ)
    (σ : affine (A := K) (MonoidAlgebra K Y) ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J))
    (hσ : affineMap (θ : L →ₐ[K] MonoidAlgebra K Y) = σ ≫ BorelQuotientGeometry.inclusion L J)
    (z : affine (A := K) K ⟶ affine (A := K) (MonoidAlgebra K Y))
    (x : affine (A := K) K ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J)) :
    Commute (z ≫ σ) x := by
  let P := GroupSchemeKernel.pointHom (BorelQuotientGeometry.inclusion L J) (affine (A := K) K)
  have hz : P (z ≫ σ) = z ≫ affineMap (θ : L →ₐ[K] MonoidAlgebra K Y) := by
    change (z ≫ σ) ≫ BorelQuotientGeometry.inclusion L J = _
    rw [Category.assoc, ← hσ]
  have hc : Commute (P (z ≫ σ)) (P x) := by
    have h := commute_of_theta L π hπ hIJ θ hθ hker (inclusion_point_mem L J x)
      ((pointsEquiv (MonoidAlgebra K Y) K).symm z)
    rw [← affineMap_point L θ z] at h
    have h2 := h.map (pointsEquiv L K).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h2
    rw [hz]
    exact h2
  exact inclusionPoints_injective L J ((map_mul P _ _).trans (hc.eq.trans (map_mul P _ _).symm))

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SectionCentrality
