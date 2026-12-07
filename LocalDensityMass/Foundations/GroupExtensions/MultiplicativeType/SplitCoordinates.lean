import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-! Scalar extension of split multiplicative-type homomorphisms.
The coordinates of (D_S(M)) are the ordinary, finitely supported group algebra.
The coordinate interpretation uses Mathlib's `AlgebraicGeometry.hopfSpec.fullyFaithful`
for commutative Hopf algebras. On geometric base change, TauCeti's
`AffineGroupSchemeCat.hopfSpecBaseChangeNatIso` identifies this interpretation
with scalar extension of coordinates. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

variable {A R M S T : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]

/-- The coordinate Hopf morphism for (D_S(M) → G_S), with (G = \mathrm{Spec}(R)). -/
abbrev SplitHom (A R M S : Type*) [CommRing A] [CommRing R] [HopfAlgebra A R]
    [CommGroup M] [CommRing S] [Algebra A S] :=
  S ⊗[A] R →ₐc[S] MonoidAlgebra S M

/-- A scalar-extended map is determined by its restriction to (1 ⊗ R). -/
def restrictSplit (f : SplitHom A R M S) : R →ₐ[A] MonoidAlgebra S M :=
  (AlgHom.liftEquiv A S R (MonoidAlgebra S M)).symm f.toAlgHom

@[simp]
theorem restrictSplit_apply (f : SplitHom A R M S) (r : R) :
    restrictSplit f r = f (1 ⊗ₜ[A] r) := rfl

theorem restrictSplit_injective :
    Function.Injective (restrictSplit (A := A) (R := R) (M := M) (S := S)) := by
  intro f g h
  exact BialgHom.coe_toAlgHom_injective ((AlgHom.liftEquiv A S R _).symm.injective h)

/-- Base change of an integral Hopf morphism, using the canonical model (S[M]). -/
def baseChangeSplit (f : R →ₐc[A] MonoidAlgebra A M) : SplitHom A R M S :=
  (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id S S) f)

@[simp]
theorem restrictSplit_baseChangeSplit (f : R →ₐc[A] MonoidAlgebra A M) :
    restrictSplit (baseChangeSplit (S := S) f) =
      (MonoidAlgebra.mapAlgHom M (Algebra.ofId A S)).comp f.toAlgHom := by
  ext1 r
  simp [baseChangeSplit]

/-- Scalar extension along (S → T), with both extensions of (R) compared canonically. -/
def changeSplit (φ : S →ₐ[A] T) (f : SplitHom A R M S) : SplitHom A R M T := by
  letI : Algebra S T := φ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  exact (MonoidAlgebra.scalarTensorBialgEquiv S T (G := M)).toBialgHom.comp
    ((Bialgebra.TensorProduct.map (BialgHom.id T T) f).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S R T).symm.toBialgHom)

@[simp]
theorem restrictSplit_changeSplit (φ : S →ₐ[A] T) (f : SplitHom A R M S) :
    restrictSplit (changeSplit φ f) = (MonoidAlgebra.mapAlgHom M φ).comp (restrictSplit f) := by
  letI : Algebra S T := φ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  apply AlgHom.ext
  intro r
  change (MonoidAlgebra.scalarTensorBialgEquiv S T (G := M))
      ((Bialgebra.TensorProduct.map (BialgHom.id T T) f)
        ((TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S R T).symm
          (1 ⊗ₜ[A] r))) =
    MonoidAlgebra.mapAlgHom M φ (f (1 ⊗ₜ[A] r))
  simp only [
    TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
    Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    MonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul]
  all_goals
    ext m
    simp only [MonoidAlgebra.coeff_mapAlgHom] <;> rfl

end LocalDensityMass.Foundations.ConradB35
