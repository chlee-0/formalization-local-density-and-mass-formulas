import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! Complete whole coordinate composition law, without source-group
and tensor-comparison wrappers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (B T : Type u) [CommRing B] [Algebra k B] [CommRing T] [Algebra k T]

/-- Spec postcomposition preserves all global coordinates. -/
theorem coordinates_spec_comp (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ AffineEtaleReduction.affine (A := k) T) (φ : B →ₐ[k] T) :
    NaiveOrthogonal.affineOverHomEquiv B X (g ≫ AffineEtaleReduction.affineMap φ) =
      (NaiveOrthogonal.affineOverHomEquiv T X g).comp φ := by
  apply AlgHom.ext
  intro b
  exact congrArg (fun f : CommRingCat.of B ⟶ NaiveOrthogonal.globalRing X => f b)
    (NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of B)
      (CommRingCat.of T) g.left (CommRingCat.ofHom φ.toRingHom))

end LocalDensityMass.ComponentAffine
