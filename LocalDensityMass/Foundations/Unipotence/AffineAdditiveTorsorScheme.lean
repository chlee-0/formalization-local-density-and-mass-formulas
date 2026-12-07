import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorAlgebra

/-! An affine additive torsor with the given tensor-square isomorphism and cocycle
is trivial as a scheme over the base. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.AffineAdditiveTorsorScheme
universe u
variable (A : Type u) [CommRing A]

/-- Literal variable renaming connects the checked one-variable algebra
criterion to the polynomial model of the represented additive GROUP. -/
def unitPolynomialEquiv : MvPolynomial Unit A ≃ₐ[A] AdditiveGroupScheme.Ring A :=
  MvPolynomial.renameEquiv A Equiv.ulift.symm

theorem unitPolynomialEquiv_X :
    unitPolynomialEquiv A (MvPolynomial.X ()) = AdditiveGroupScheme.coordinate A := by
  simp [unitPolynomialEquiv, MvPolynomial.renameEquiv, AdditiveGroupScheme.coordinate]

/-- Algebra equivalences induce affine isomorphisms over
the same base, with both whole Spec maps. -/
def affineIso {R S : Type u} [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
    (e : R ≃ₐ[A] S) :
    AffineEtaleReduction.affine (A := A) S ≅ AffineEtaleReduction.affine (A := A) R :=
  Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A S))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact e.commutes a)

variable (S : Type u) [CommRing S] [Algebra A S] [Module.FaithfullyFlat A S]
  (e : S ⊗[A] S ≃ₐ[S] AdditiveGroupScheme.Ring S)
  (hcocycle : AdditiveDescentCocycle.differential A S
    (e.symm (AdditiveGroupScheme.coordinate S)) = 0)

/-- Recover the base-polynomial coordinate from the affine-line tensor square and its cocycle, without a point section. -/
def polynomialIso : AdditiveGroupScheme.Ring A ≃ₐ[A] S := by
  let e₀ := e.trans (unitPolynomialEquiv S).symm
  have h₀ : AdditiveDescentCocycle.differential A S
      (e₀.symm (MvPolynomial.X ())) = 0 := by
    change AdditiveDescentCocycle.differential A S
      (e.symm (unitPolynomialEquiv S (MvPolynomial.X ()))) = 0
    rw [unitPolynomialEquiv_X]
    exact hcocycle
  let q := Classical.choice
    (AffineAdditiveTorsorAlgebra.exists_polynomial_algEquiv A S e₀ h₀)
  exact (unitPolynomialEquiv A).symm.trans q

/-- The entire affine scheme is the same represented additive line over
the base, conditional only on the displayed torsor data. -/
def additiveSchemeIso :
    AffineEtaleReduction.affine (A := A) S ≅ AdditiveGroupScheme.object A :=
  affineIso A (polynomialIso A S e hcocycle)

/-- Underlying affine ONE-space isomorphism over the base.
No group structure on the total space or splitting of a group extension is
received or asserted. Source torsor producers remain separate obligations. -/
def affineLineIso :
    AffineEtaleReduction.affine (A := A) S ≅ AdditiveGroupScheme.affineLine A :=
  additiveSchemeIso A S e hcocycle ≪≫ AdditiveGroupScheme.affineLineIso A

end LocalDensityMass.AffineAdditiveTorsorScheme
