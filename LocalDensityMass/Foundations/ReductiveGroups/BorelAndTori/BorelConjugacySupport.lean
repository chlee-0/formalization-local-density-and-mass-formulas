import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Support for Borel conjugacy

Uses the public API of TauCeti for quotient bialgebras, conjugation, stabilizers and Borels.
-/

open CategoryTheory WithConv TauCeti TauCeti.HopfIdeal
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v w

/-! ### Quotient bialgebra maps, point conjugation, closed subgroups of closed subgroups -/

section Glue

/-- The quotient bialgebra morphism is surjective (TauCeti `Bialgebra/Quotient.lean`). -/
theorem mkBialgHom_surjective {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]
    (J : Ideal H) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal] :
    Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := R) J) :=
  Bialgebra.Quotient.mkBialgHom_surjective (R := R) J

/-- A morphism of affine groups intertwines conjugation by a point with conjugation by
its image (TauCeti `Hopf/PointConjugation.lean`). -/
theorem comp_pointConjugationAlgHom_mapDomain {R H K : Type*} [CommSemiring R] [CommSemiring H]
    [CommSemiring K] [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K] (π : H →ₐc[R] K)
    (g : WithConv (K →ₐ[R] R)) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain π g)) =
      (HopfAlgebra.pointConjugationAlgHom g).comp π.toAlgHom :=
  BialgHom.comp_pointConjugationAlgHom_mapDomain π g

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [_root_.HopfAlgebra R H]

/-- Conjugating a closed subgroup inside another closed subgroup agrees with conjugating
its image in the ambient group (TauCeti `HopfIdeal/Conjugation.lean`). -/
theorem conjugate_comapOfSurjective {K : Type w} [CommRing K] [_root_.HopfAlgebra R K]
    (I : HopfIdeal R K) (π : H →ₐc[R] K) (hπ : Function.Surjective π)
    (g : WithConv (K →ₐ[R] R)) :
    (I.comapOfSurjective π hπ).conjugate (WithConv.toConv (g.ofConv.comp π.toAlgHom)) =
      (I.conjugate g).comapOfSurjective π hπ :=
  TauCeti.HopfIdeal.conjugate_comapOfSurjective I π hπ g

/-- Conjugate closed subgroups of a closed subgroup are conjugate in the ambient group,
using the image of the same conjugating point (TauCeti `HopfIdeal/Conjugation.lean`). -/
theorem exists_conjugate_eq_comapOfSurjective {K : Type w} [CommRing K] [_root_.HopfAlgebra R K]
    (I J : HopfIdeal R K) (π : H →ₐc[R] K) (hπ : Function.Surjective π)
    (h : ∃ g : WithConv (K →ₐ[R] R), I.conjugate g = J) :
    ∃ g : WithConv (H →ₐ[R] R),
      (I.comapOfSurjective π hπ).conjugate g = J.comapOfSurjective π hπ :=
  TauCeti.HopfIdeal.exists_conjugate_eq_comapOfSurjective I J π hπ h

end Glue

section IdentityComponent

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A connected closed subgroup of a closed subgroup `N` is contained in the identity
component of `N` (TauCeti `HopfIdeal/IdentityComponent.lean`). -/
theorem identityComponent_le_of_le {I J : HopfIdeal k H} (hIJ : I ≤ J)
    (hJ : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    I.identityComponent ≤ J :=
  TauCeti.HopfIdeal.identityComponent_le_of_le hIJ hJ

end IdentityComponent

section Subgroup

variable {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- A closed subgroup of a closed subgroup is a Borel candidate exactly when it is one in the
ambient group (TauCeti `Borel/Subgroup.lean`). -/
theorem isBorelCandidate_comapOfSurjective_iff (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f)) (J : HopfIdeal k K) :
    IsBorelCandidate k H (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf) ↔
      IsBorelCandidate k K J :=
  TauCeti.HopfIdeal.isBorelCandidate_comapOfSurjective_iff f hf J

/-- Restricting the ambient group of a Borel subgroup to a closed subgroup containing it
preserves the Borel property (TauCeti `Borel/Subgroup.lean`). -/
theorem isBorelOverAlgClosed_of_comapOfSurjective (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    {J : HopfIdeal k K}
    (hJ : IsBorelOverAlgClosed k H
      (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf)) :
    IsBorelOverAlgClosed k K J :=
  TauCeti.HopfIdeal.IsBorelOverAlgClosed.of_comapOfSurjective f hf hJ

/-- A Borel subgroup contained in the subgroup cut out by `I` is Borel in that subgroup
(TauCeti `Borel/Subgroup.lean`). -/
theorem isBorelOverAlgClosed_map_of_le {I J : HopfIdeal k H}
    (hJ : IsBorelOverAlgClosed k H J) (hIJ : I ≤ J) :
    IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)) :=
  TauCeti.HopfIdeal.IsBorelOverAlgClosed.map_of_le hJ hIJ

end Subgroup

/-! ### Dimension drop for proper closed subgroups -/

section Dimension

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]

/-- A proper closed subgroup of a reduced geometrically connected affine group has
dimension at least one less (TauCeti `HopfIdeal/Dimension.lean`). -/
theorem ringKrullDim_quotient_add_one_le (I : HopfIdeal k H) [IsReduced H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (hI : I ≠ ⊥) :
    ringKrullDim (H ⧸ I.toIdeal) + 1 ≤ ringKrullDim H :=
  TauCeti.HopfIdeal.ringKrullDim_quotient_add_one_le I hH hI

/-- A proper smooth closed subgroup of a smooth geometrically connected affine group has
strictly smaller Lie dimension (TauCeti `HopfIdeal/Dimension.lean`). -/
theorem finrank_quotientLie_lt (I : HopfIdeal k H)
    [Algebra.Smooth k H] [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (hI : I ≠ ⊥) :
    Module.finrank k
        (Derivation k (H ⧸ I.toIdeal) (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) <
      Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  TauCeti.HopfIdeal.finrank_quotientLie_lt I hH hI

end Dimension

/-! ### Stabilizers of lines and rational points -/

section Stabilizer

/-- A rational point lies in the stabilizer of `W` exactly when its action carries `W` onto
itself (TauCeti `Representation/Stabilizer.lean`). -/
theorem mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff {k : Type u} (H : Type v) {M : Type w}
    [Field k] [CommRing H] [_root_.HopfAlgebra k H] [AddCommGroup M] [Module k M]
    [Comodule k H M] (W : Submodule k M) (g : WithConv (H →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (W.stabilizerHopfIdeal H) (CommAlgCat.of k k) ↔
      W.map (Comodule.basePointsRepresentation M g) = W :=
  Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (H := H) W g

/-- The rational points of the stabilizer of the line `k ∙ m` are exactly the rational points
fixing the base point `[m]` of its projective orbit (TauCeti
`ProjectiveOrbit/Solvability.lean`). -/
theorem mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff {k H : Type u} [Field k]
    [CommRing H] [_root_.HopfAlgebra k H]
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (g : WithConv (H →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) ↔
      Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) =
        Comodule.projectiveOrbitMap (H := H) m hm
          (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) :=
  TauCeti.Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm g

end Stabilizer

/-! ### Borel candidates in conjugates of a closed subgroup -/

section Candidate

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A Borel candidate lies in a conjugate of `D` as soon as every reduced connected closed
subgroup with solvable rational points does (TauCeti `Borel/ProjectiveOrbit.lean`). -/
theorem isBorelCandidate_exists_conjugate_le {D J : HopfIdeal k H}
    (hJ : IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) J)
    (hD : ∀ (I : HopfIdeal k H)
      [IsReduced (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I)]
      [ConnectedSpace (PrimeSpectrum
        (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I))]
      [Group.IsSolvable (WithConv
        ((FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I) →ₐ[k] k))],
      ∃ g : WithConv (H →ₐ[k] k), D.conjugate g ≤ I) :
    ∃ g : WithConv (H →ₐ[k] k), D.conjugate g ≤ J :=
  TauCeti.HopfIdeal.IsBorelCandidate.exists_conjugate_le hJ hD

end Candidate

/-! ### Transfer of Borel conjugacy from closed subgroups -/

section Transfer

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Two ambient Borel subgroups contained in a closed subgroup are conjugate in the ambient
group whenever Borel subgroups of that closed subgroup are conjugate (TauCeti
`Borel/Conjugacy/Basic.lean`). -/
theorem exists_conjugate_eq_of_isBorelOverAlgClosed_of_quotient
    (P : HopfIdeal k H)
    (hconj : ∀ I J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H P),
      IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H P) I →
      IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H P) J →
      ∃ g : WithConv (FiniteTypeCommHopfAlgCat.quotient H P →ₐ[k] k), I.conjugate g = J)
    {I J : HopfIdeal k H}
    (hI : IsBorelOverAlgClosed k H I) (hJ : IsBorelOverAlgClosed k H J)
    (hPI : P ≤ I) (hPJ : P ≤ J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J :=
  TauCeti.HopfIdeal.exists_conjugate_eq_of_isBorelOverAlgClosed_of_quotient
    P hconj hI hJ hPI hPJ

/-- **Borel conjugacy reduces to smooth connected affine groups** (TauCeti
`Borel/Conjugacy/Basic.lean`). -/
theorem exists_conjugate_eq_of_isBorelOverAlgClosed_of_smooth_connected
    (hconj : ∀ (K : FiniteTypeCommHopfAlgCat.{u, u} k),
      Algebra.Smooth k K → geometricallyConnectedCommHopfAlgProperty k K.obj →
      ∀ I J : HopfIdeal k K, IsBorelOverAlgClosed k K I → IsBorelOverAlgClosed k K J →
      ∃ g : WithConv (K →ₐ[k] k), I.conjugate g = J)
    {I J : HopfIdeal k H}
    (hI : IsBorelOverAlgClosed k H I) (hJ : IsBorelOverAlgClosed k H J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J :=
  TauCeti.HopfIdeal.exists_conjugate_eq_of_isBorelOverAlgClosed_of_smooth_connected
    hconj hI hJ

end Transfer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
