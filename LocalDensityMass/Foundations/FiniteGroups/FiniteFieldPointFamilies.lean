import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! ONE finite-dimensional coefficient field carries a finite family
of affine points, with every coordinate value retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFieldPointSupport
variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

omit [Fintype k] in
/-- Finite families retain ALL values in ONE finite-dimensional intermediate field. -/
theorem finite_field_family {J : Type u} [Fintype J] (f : J → R →ₐ[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∃ q : J → R →ₐ[k] E, ∀ i r, E.val (q i r) = f i r := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let t : Finset K := Finset.univ.biUnion (fun i => s.image (f i))
  let E := IntermediateField.adjoin k (t : Set K)
  have hE : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hall (i : J) (r : R) : f i r ∈ E := by
    let C : Subalgebra k R := E.toSubalgebra.comap (f i)
    have ht : C = ⊤ := by
      apply top_unique
      rw [← hs]
      apply Algebra.adjoin_le
      intro x hx
      apply IntermediateField.subset_adjoin
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
    have hr : r ∈ C := by rw [ht]; trivial
    exact hr
  exact ⟨E,hE,fun i => (f i).codRestrict E.toSubalgebra (hall i),fun _ _ => rfl⟩
end LocalDensityMass.FiniteFieldPointSupport

namespace LocalDensityMass.AffineFiniteFieldPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]
  (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] [LocallyOfFiniteType G.hom]

omit [Fintype k] in
/-- Finite point families, including empty families, share ONE full scalar square. -/
theorem factor_family {J : Type u} [Fintype J]
    (p : J → (AffineEtaleReduction.affine (A := k) K ⟶ G)) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∃ q : J → (AffineEtaleReduction.affine (A := k) E ⟶ G),
        ∀ i, AffineEtaleReduction.affineMap E.val ≫ q i = p i := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType G
  obtain ⟨E,hE,q,hq⟩ := FiniteFieldPointSupport.finite_field_family R
    (fun i => AffineEtaleReduction.coordinates R (p i ≫ (ComponentAffine.globalIso G).hom))
  refine ⟨E,hE,fun i => AffineEtaleReduction.affineMap (q i) ≫ (ComponentAffine.globalIso G).inv,?_⟩
  intro i
  have hh : E.val.comp (q i) = AffineEtaleReduction.coordinates R (p i ≫ (ComponentAffine.globalIso G).hom) :=
    AlgHom.ext (hq i)
  rw [← Category.assoc,← AffineEtaleReduction.affineMap_comp,hh,
    AffineEtaleReduction.affineMap_coordinates,Category.assoc,Iso.hom_inv_id,Category.comp_id]
end LocalDensityMass.AffineFiniteFieldPoints
