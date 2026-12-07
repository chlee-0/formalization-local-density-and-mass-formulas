import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.FiniteFunctionGroup
universe u
variable {k B R : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

theorem closed_coordinates_surjective
    (j : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) B)
    [IsClosedImmersion j.left] : Function.Surjective (AffineEtaleReduction.coordinates B j) := by
  let φ := AffineEtaleReduction.coordinates B j
  have hj : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    change IsClosedImmersion (AffineEtaleReduction.affineMap φ).left
    rw [AffineEtaleReduction.affineMap_coordinates]
    infer_instance
  letI := hj
  intro r
  obtain ⟨s,hs⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom φ.toRingHom))).2 ((Scheme.ΓSpecIso (.of R)).inv r)
  refine ⟨(Scheme.ΓSpecIso (.of B)).hom s,?_⟩
  have h := congrArg (fun f => f s) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))
  change (Scheme.ΓSpecIso (.of R)).hom ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop s) =
    φ ((Scheme.ΓSpecIso (.of B)).hom s) at h
  rw [hs] at h
  exact h.symm.trans ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.apply_symm_apply r)
end LocalDensityMass.FiniteFunctionGroup
