import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.AlgebraicGeometry.Gluing

/-! Affine tests detect whole maps from arbitrary schemes over the base. The affine open cover supplies the scalar algebras. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineSchemeTest
universe u
variable {k : Type u} [CommRing k]

/-- No reducedness,affineness or quasi-compactness assumption on X or Y. -/
theorem hom_ext {X Y : Over (NaiveOrthogonal.Base (A := k))} (f g : X ⟶ Y)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ∀ a : AffineEtaleReduction.affine (A := k) T ⟶ X, a ≫ f = a ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  let U := X.left.affineOpenCover
  apply U.openCover.hom_ext f.left g.left
  intro i
  let T := (U.X i)
  let alpha : k →+* T := (Spec.preimage (U.f i ≫ X.hom)).hom
  letI : Algebra k T := alpha.toAlgebra
  let a : AffineEtaleReduction.affine (A := k) T ⟶ X := Over.homMk (U.f i) (by
    change U.f i ≫ X.hom = Spec.map (Spec.preimage (U.f i ≫ X.hom))
    exact (Spec.map_preimage _).symm)
  exact congrArg (fun z : AffineEtaleReduction.affine (A := k) T ⟶ Y => z.left) (h T a)
end LocalDensityMass.AffineSchemeTest
