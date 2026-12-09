import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Separation.Connected
import Mathlib.AlgebraicGeometry.AffineSpace

/-! The zero-dimensional branch of the splitting of the unipotent kernel over the base field.
Reducedness is essential: connected infinitesimal groups are not discarded.
The counit, not a geometric point count, recovers every coefficient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.ZeroDimensionalGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory

/-- A connected reduced zero-dimensional Noetherian algebra with a base-field augmentation has no coefficients beyond that field. -/
theorem algebraMap_surjective {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] [IsReduced R]
    [ConnectedSpace (PrimeSpectrum R)] (ε : R →ₐ[k] k)
    (hd : ringKrullDim R = 0) : Function.Surjective (algebraMap k R) := by
  letI : Nontrivial R := ε.toRingHom.domain_nontrivial
  letI : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  letI : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  letI : Subsingleton (PrimeSpectrum R) := PreconnectedSpace.trivial_of_discrete
  let hf : IsField R := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance
  letI := hf.toField
  intro r
  refine ⟨ε r, ε.injective ?_⟩
  exact ε.commutes (ε r)

variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [IsReduced G.left] [ConnectedSpace G.left]

/-- Dimension zero of the same scheme makes its whole Gamma algebra
scalar,using its group counit over k. No algebraic closure is needed. -/
theorem coordinate_algebraMap_surjective (hd : topologicalKrullDim G.left = 0) :
    Function.Surjective (algebraMap k (NaiveOrthogonal.globalRing G)) := by
  letI := ComponentAffine.globalFiniteType G
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing G) :=
    Algebra.FiniteType.isNoetherianRing k _
  letI : ConnectedSpace (PrimeSpectrum (NaiveOrthogonal.globalRing G)) :=
    (ComponentAffine.globalIso G).hom.left.homeomorph.surjective.connectedSpace
      (ComponentAffine.globalIso G).hom.left.continuous
  have he := G.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq G.left.isoSpec.hom
  have hr : ringKrullDim (NaiveOrthogonal.globalRing G) = 0 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact he.symm.trans hd
  exact algebraMap_surjective (GroupGammaUnitFibre.counit G) hr

/-- Every morphism from every scheme test is the group unit. The
entire coordinate algebra is used,including nonreduced/nonaffine tests. -/
theorem point_eq_one (hd : topologicalKrullDim G.left = 0)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) : p = 1 := by
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  apply (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X).injective
  apply AlgHom.ext
  intro r
  obtain ⟨a,rfl⟩ := coordinate_algebraMap_surjective G hd r
  rw [AlgHom.commutes,AlgHom.commutes]

/-- This is the whole identity map equation, not just triviality on fields. -/
theorem identity_eq_one (hd : topologicalKrullDim G.left = 0) :
    (𝟙 G : G ⟶ G) = 1 := point_eq_one G hd G (𝟙 G)

/-- The structure map and unit are both inverse maps. -/
def unitIso (hd : topologicalKrullDim G.left = 0) :
    G ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) where
  hom := CartesianMonoidalCategory.toUnit G
  inv := η[G]
  hom_inv_id := (identity_eq_one G hd).symm
  inv_hom_id := Subsingleton.elim _ _

/-- Affine zero-space over the base, with its projection. -/
abbrev affineZero (k : Type u) [CommRing k] : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (AffineSpace (ULift.{u} Empty) (NaiveOrthogonal.Base (A := k)) ↘
    NaiveOrthogonal.Base (A := k))

/-- The empty-coordinate affine space is the unit scheme over k. -/
def affineZeroUnitIso (k : Type u) [CommRing k] :
    affineZero k ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) where
  hom := CartesianMonoidalCategory.toUnit _
  inv := Over.homMk
    (AffineSpace.homOfVector (𝟙 (NaiveOrthogonal.Base (A := k)))
      (fun i : ULift.{u} Empty => i.down.elim)) (by simp)
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · simp
    · intro i
      exact i.down.elim
  inv_hom_id := Subsingleton.elim _ _

/-- The zero-dimensional branch gives an Over-k scheme isomorphism
with affine space of dimension zero, not a supplied affine model. -/
def affineZeroIso (hd : topologicalKrullDim G.left = 0) : G ≅ affineZero k :=
  (unitIso G hd).trans (affineZeroUnitIso k).symm

end LocalDensityMass.ZeroDimensionalGroup
