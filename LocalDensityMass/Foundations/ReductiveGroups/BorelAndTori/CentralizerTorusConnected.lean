import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ConjugationCentralizer
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.TorusCharacterLattice
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerConnected
import TauCeti.Algebra.AlgebraicGroup.Borel.Basic

/-! # The centralizer of a maximal torus (background for Milne 17.61(a))

For the whole centralizer Hopf ideal `C = C_G(T)` of `π : L →ₐc[K] K[X]`:
* `smooth_quotient_centralizer` (any field `K`, smooth finite-type `L`, any `π`): `C` is smooth
 (Milne 13.10; `smooth_quotient_centralizerHopfIdeal`).
* `geometricallyConnected_quotient_centralizer_of_isMaximalTorus` (`K` algebraically closed,
 `L` smooth and geometrically connected, `π` surjective with maximal-torus kernel): `C` is
 geometrically connected (Milne 13.33(e) and 13.34(a)), since `C_G(T) = Z_G(λ)` and the Levi subgroup is connected.
* `isBorelCandidate_centralizer_of_isMaximalTorus_of_solvable`: CONDITIONAL on the explicit
 premise that `C` is geometrically solvable (Milne 17.28, open), `C` is a Borel candidate.
No reductivity premise; quotients are not reduced first.
-/

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v w

/-- **`C_G(D)` is smooth (Milne 13.10)** for a smooth finite-type affine group over a field and
any bialgebra map `π : L → K[X]`. Whole centralizer ideal. -/
theorem smooth_quotient_centralizer {K : Type u} [Field K]
    (L : FiniteTypeCommHopfAlgCat.{u, v} K) [Algebra.Smooth K L] {X : Type w} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) :
    smoothCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj := by
  classical
  have : IsNoetherianRing L := Algebra.FiniteType.isNoetherianRing K L
  exact (smoothCommHopfAlgProperty_iff _).mpr (smooth_quotient_centralizerHopfIdeal π)

/-- **`C_G(T)` is geometrically connected (Milne 13.33(e), 13.34(a)).** For `K` algebraically
closed, `G = Spec L` smooth and geometrically connected, and `π` surjective with maximal-torus
kernel, the whole centralizer quotient is geometrically connected. -/
theorem geometricallyConnected_quotient_centralizer_of_isMaximalTorus {K : Type u} [Field K]
    [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj := by
  obtain ⟨ψ, hψ⟩ := exists_cocharacter_centralizerHopfIdeal_eq_of_isMaximalTorus L π hπ hT
  rw [hψ]
  exact geometricallyConnected_quotient_levi L hL (cocharacterOf π ψ)

/-- **`C_G(T)` is a Borel candidate, CONDITIONAL on geometric solvability** (Milne 17.28, not
proved here): with the premises of `geometricallyConnected_quotient_centralizer_of_isMaximalTorus`
and an explicit solvability premise `hS`, the whole centralizer ideal is a Borel candidate. -/
theorem isBorelCandidate_centralizer_of_isMaximalTorus_of_solvable {K : Type u} [Field K]
    [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hS : geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj) :
    HopfIdeal.IsBorelCandidate K L (BialgHom.centralizerHopfIdeal π) :=
  (HopfIdeal.isBorelCandidate_iff K L _).mpr
    ⟨smooth_quotient_centralizer L π,
      geometricallyConnected_quotient_centralizer_of_isMaximalTorus L hL π hπ hT, hS⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
