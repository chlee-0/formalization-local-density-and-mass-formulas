import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ReducedTestDiagonal
variable {k : Type u} [Field k]
/-- Faithful field scalars detect whole affine rational points. -/
theorem rational_scalar_injective (K : Type u) [Field K] [Algebra k K]
    (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] :
    Function.Injective (fun p : AffineEtaleReduction.affine (A := k) k ⟶ G =>
      AffineEtaleReduction.affineMap (Algebra.ofId k K) ≫ p) := by
  intro p q hpq
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  apply (AffineEtaleReduction.coordinatesEquiv (NaiveOrthogonal.globalRing G)).injective
  ext b
  apply (algebraMap k K).injective
  change (Algebra.ofId k K) (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
    (p ≫ (ComponentAffine.globalIso G).hom) b) =
      (Algebra.ofId k K) (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
        (q ≫ (ComponentAffine.globalIso G).hom) b)
  have h := congrArg (fun z => AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
    (z ≫ (ComponentAffine.globalIso G).hom) b) hpq
  simpa only [Category.assoc,AffineEtaleReduction.coordinates_comp,AlgHom.comp_apply] using h
end LocalDensityMass.ReducedTestDiagonal
