import LocalDensityMass.Geometry.Residual.ResidualProductGeometricSmooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! Fpqc descent for the same phi and its field pullback.
The only classical input remains the explicit generic the tangent-space criterion. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
universe u
namespace LocalDensityMass

private theorem smooth_of_scalarPullback {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y)
    (h : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left) :
    Smooth f.left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  let B := Over.pullback b
  letI : Surjective b := by
    change Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    infer_instance
  letI : Flat b := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  letI : QuasiCompact b := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    infer_instance
  have hsq : IsPullback (pullback.fst X.hom b) ((B.map f).left)
      f.left (pullback.fst Y.hom b) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback Y.hom b)
    · have wK : (B.map f).left ≫ pullback.snd Y.hom b = pullback.snd X.hom b :=
        (B.map f).w
      rw [wK, f.w]
      exact IsPullback.of_hasPullback X.hom b
    · exact (pullback.lift_fst _ _ _).symm
  have hcover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.fst Y.hom b) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip hcover h

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]

/-- Same whole residue field-morphism is smooth, conditional only on exact generic the tangent-space criterion.
The field-cover hypotheses and pullback square are internal. -/
theorem residualProduct_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    Smooth (L.residualProductMap D m hm).left := by
  exact smooth_of_scalarPullback (K := K) (L.residualProductMap D m hm)
    (L.residualProduct_geometric_smooth_of_smoothness D m hm K Smoothness)

end BasedLattice
end LocalDensityMass
