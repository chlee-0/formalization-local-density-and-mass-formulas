import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.Comodule
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientInclusion
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-! # unipotence of the smooth unipotent quotient

* `isUnipotent_affine_of_smoothUnipotent`: over an algebraically closed field `K`, a finite-type
 commutative Hopf algebra `H` with TauCeti's `smoothUnipotentCommHopfAlgProperty K H` gives `SchemeLinear.IsUnipotent (affine H)` for the Spec group `specGroup H`;
* `isUnipotent_closureQuotientObject`: the same for the same quotient
 `Q = FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I`, ANY whole Hopf ideal `I`.

Proof from existing suppliers only: the smooth conjunct gives `IsReduced H` (TauCeti
`isReduced_of_smooth`); the geometric points conjunct transports from `AlgebraicClosure K` to `K`
(TauCeti `geometricallyUnipotentPointsCommHopfAlgProperty.forall_isUnipotentPoint`); TauCeti's
Kolchin fixed vector (`Comodule.hasNonzeroFixedVector_of_forall_isUnipotentPoint`) applies to every
 `nativeComodule`; `isUnipotent_affine_of_hasNonzeroFixedVector` concludes.
Reducedness is derived from smoothness, not assumed. No characteristic restriction.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

attribute [local instance] specGroup

/-- `affine H` has affine underlying scheme. -/
local instance closureQuotientUnipotentAffineCentre {K : Type u} [Field K] (H : Type u) [CommRing H]
    [Algebra K H] : IsAffine (LocalDensityMass.AffineEtaleReduction.affine (A := K) H).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Over an algebraically closed field, TauCeti smooth unipotence of a finite-type
commutative Hopf algebra gives unipotence of its Spec group. -/
theorem isUnipotent_affine_of_smoothUnipotent {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) (h : smoothUnipotentCommHopfAlgProperty K H) :
    LocalDensityMass.SchemeLinear.IsUnipotent
      (LocalDensityMass.AffineEtaleReduction.affine (A := K) H) := by
  have hsu := (smoothUnipotentCommHopfAlgProperty_iff K H).mp h
  haveI : Algebra.Smooth K H := hsu.1
  haveI : IsReduced H := TauCeti.isReduced_of_smooth K H
  have hpts := TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty.forall_isUnipotentPoint
    ((geometricallyUnipotentPointsCommHopfAlgProperty_iff K (_root_.CommHopfAlgCat.of K H)).mpr
      hsu.2)
  apply isUnipotent_affine_of_hasNonzeroFixedVector
  intro W _ _ _ _ N c s
  letI : TauCeti.Comodule K H W := nativeComodule H c s
  exact TauCeti.Comodule.hasNonzeroFixedVector_of_forall_isUnipotentPoint hpts

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
  (I : HopfIdeal K (nativeBaseChangeFT G K))

/-- The same quotient `Q` of the closure fibre, for ANY Hopf ideal `I`: TauCeti
smooth unipotence of `Q` (premise (b) of the radical clause) gives unipotence of
`affine Q`. -/
theorem isUnipotent_closureQuotientObject
    (h : smoothUnipotentCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    LocalDensityMass.SchemeLinear.IsUnipotent (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :=
  isUnipotent_affine_of_smoothUnipotent _ h

end

end LocalDensityMass.Foundations.ReductiveGroups
