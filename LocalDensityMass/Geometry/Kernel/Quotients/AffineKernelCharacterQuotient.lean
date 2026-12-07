import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterCoordinate
import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme

/-! Construct the scheme quotient-map candidate and its whole graph
unit fibre/faithful-flat coordinates from the top extension. No bottom
quotient map,section,coordinate or bottom group law is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCharacterQuotient
open AffineEtaleReduction AffineGaExtensionDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance schemeQuotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ affine (A := k) S) [IsMonHom n]
  (hk : IsPullback n (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]

/-- The algebra's faithful flatness gives the top scheme cover. -/
theorem projection_flat_surjective [Module.FaithfullyFlat R S] :
    Flat (projection (k := k) R S).left ∧ Surjective (projection (k := k) R S).left := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  exact (flat_and_surjective_SpecMap_iff _).mpr
    ((RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance)

include hk in
/-- Own descended regular function,triangular scheme map,whole negative graph
unit pullback,right triangle and same Gamma faithful flatness.
No IsMonHom assertion for this scheme map. The bottom multiplication is OPEN. -/
theorem exists_scheme_map [Module.FaithfullyFlat R S] :
    ∃ t : affine (A := k) S ⟶ AdditiveGroupScheme.object k,
      η[affine (A := k) S] ≫ t = η[AdditiveGroupScheme.object k] ∧ n ≫ t = φ ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) S) (a : X ⟶ N),
        (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ)) ∧
      IsPullback (GaGraphPushout.graph n φ) (toUnit N)
        (GaGraphQuotientScheme.map (projection (k := k) R S) t)
        η[affine (A := k) R ⊗ AdditiveGroupScheme.object k] ∧
      ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map (projection (k := k) R S) t =
        ProductQuotientWittFactor.right ∧
      Flat (GaGraphQuotientScheme.map (projection (k := k) R S) t).left ∧
      Surjective (GaGraphQuotientScheme.map (projection (k := k) R S) t).left ∧
      (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map (projection (k := k) R S) t)).toRingHom.FaithfullyFlat := by
  obtain ⟨t,ht,hn,ha⟩ := AffineKernelCharacterCoordinate.exists_regularMap R S n hk φ
  obtain ⟨hf,hs⟩ := projection_flat_surjective (k := k) R S
  obtain ⟨hqf,hqs⟩ := GaGraphQuotientScheme.flat_surjective (projection (k := k) R S) t hf hs
  refine ⟨t,ht,hn,ha,GaGraphQuotientScheme.graph_isPullback _ t n hk φ hn,
    GaGraphQuotientScheme.right_triangle _ t ht,hqf,hqs,?_⟩
  letI : IsAffine (affine (A := k) S).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  letI : IsAffine (affine (A := k) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (affine (A := k) S ⊗ AdditiveGroupScheme.object k).left :=
    GaGraphQuotientScheme.product_affine
  letI : IsAffine (affine (A := k) R ⊗ AdditiveGroupScheme.object k).left :=
    GaGraphQuotientScheme.product_affine
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hqf,hqs⟩
end LocalDensityMass.AffineKernelCharacterQuotient
