import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType

/-! Conrad, *Reductive group schemes*, Appendix B, Definition B.1.1 (p. 280).

We work on the coordinate side of affine group schemes. Conrad starts with a fppf
cover and finitely generated character groups. Over an affine base one can refine the
cover by affine opens in its members. Each resulting affine map is flat and finitely
presented, and the cover condition is exactly that every prime of the base has a
preimage in some member. Conversely a witness at each prime gives a jointly
surjective family of these affine fppf maps. Character groups can vary between members.

In TauCeti (Apache-2.0), `DiagonalizableGroup.FiniteType` supplies the group algebra and
`CommHopfAlgCat.BaseChange` supplies its ambient category's scalar extension.
The multiplicative-type predicate in `AlgebraicGeometry.AffineGroupScheme.MultiplicativeType`
has a field base and uses algebraic-closure scalar extension, which does not give
the cover condition over a general ring. Mathlib's `AlgebraicGeometry.Sites.Fpqc`
has the cover topologies, with no diagonalizability predicate. The coordinate
translation uses the relative spectrum of commutative Hopf algebras
(`AlgebraicGeometry.hopfSpec`, Mathlib `AlgebraicGeometry.Group.Affine`).
-/

open CategoryTheory

namespace LocalDensityMass.Foundations.ConradB35

universe u

noncomputable section

/-- The coordinate-side split condition `H ≅ D_A(M)`, with `M` finitely generated. -/
def IsSplit {A : Type u} [CommRing A] (H : CommHopfAlgCat.{u} A) : Prop :=
  ∃ M : TauCeti.FGCommGrpCat.{u},
    Nonempty (H ≅ (TauCeti.DiagonalizableGroup.coordinateRing A M).obj)

/-- Affine version of Conrad B.1.1. Each prime lifts along a flat finitely
presented affine base change over which the given group is diagonalizable. -/
def IsMultiplicativeType {A : Type u} [CommRing A] (H : CommHopfAlgCat.{u} A) : Prop :=
  ∀ p : PrimeSpectrum A, ∃ B : CommAlgCat.{u} A,
    Module.Flat A B ∧ Algebra.FinitePresentation A B ∧
      (∃ q : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap A B) q = p) ∧
      IsSplit (TauCeti.CommHopfAlgCat.baseChange (K := B) H)

/-- A diagonalizable group is of multiplicative type via the identity cover. -/
theorem isMultiplicativeType_of_isSplit {A : Type u} [CommRing A]
    (H : CommHopfAlgCat.{u} A) (hsplit : IsSplit H) : IsMultiplicativeType H := by
  obtain ⟨M, ⟨e⟩⟩ := hsplit
  intro p
  refine ⟨CommAlgCat.of A A, inferInstance, inferInstance, ⟨p, ?_⟩, M, ⟨?_⟩⟩
  · change PrimeSpectrum.comap (RingHom.id A) p = p
    rw [PrimeSpectrum.comap_id]
  · exact (CommHopfAlgCat.isoMk (Bialgebra.TensorProduct.lid A H) ≪≫
      CommHopfAlgCat.ofIsoSelf H) ≪≫ e

end

end LocalDensityMass.Foundations.ConradB35
