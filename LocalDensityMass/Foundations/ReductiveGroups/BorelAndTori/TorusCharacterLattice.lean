import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.GenericCocharacterExistence
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Module.Equiv.Basic

/-! # The character lattice of a maximal torus (background for Milne 17.61(a))

`exists_cocharacter_centralizerHopfIdeal_eq` takes
`Module.Free ℤ (Additive X)` and `Module.Finite ℤ (Additive X)` as explicit premises. This file
derives them for the finish-line data: over an algebraically closed field `K`, a surjective
bialgebra map `π : L →ₐc[K] K[X]` from a finite-type commutative Hopf algebra whose kernel is a
maximal torus (indeed any torus).

* `mulEquivOfMonoidAlgebraIso`: an isomorphism `K[X] ≅ K[Y]` in `CommHopfAlgCat` gives
 `X ≃* Y`. Bialgebra maps between group algebras over a field are induced by group
 homomorphisms (TauCeti `mapDomainBialgHomPreimage`, `mapDomainBialgHom_injective`).
* `exists_mulEquiv_of_torus`: the kernel quotient is a split torus, so
 `X ≃* Multiplicative (ULift (Fin n) →₀ ℤ)` for some `n`. Rank zero is included.
* `free_finite_of_isMaximalTorus`, and the composite
 `exists_cocharacter_centralizerHopfIdeal_eq_of_isMaximalTorus`:
 `C_G(T) = Z_G(λ)` for some cocharacter `λ` of `T`, as whole Hopf ideals, with no
 remaining premise on `X`.

No reductivity is assumed.
-/

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u

/-- **Group algebras determine the group.** An isomorphism `K[X] ≅ K[Y]` of commutative Hopf
algebras over a field gives an isomorphism `X ≃* Y`. -/
noncomputable def mulEquivOfMonoidAlgebraIso {K : Type u} [Field K] {X Y : Type u}
    [CommGroup X] [CommGroup Y]
    (E : _root_.CommHopfAlgCat.of K (MonoidAlgebra K X) ≅
      _root_.CommHopfAlgCat.of K (MonoidAlgebra K Y)) :
    X ≃* Y :=
  MonoidHom.toMulEquiv (TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage K E.hom.hom)
    (TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage K E.inv.hom)
    (by
      apply TauCeti.MonoidAlgebra.mapDomainBialgHom_injective (R := K)
      rw [MonoidAlgebra.mapDomainBialgHom_comp,
        TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
        TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
        MonoidAlgebra.mapDomainBialgHom_id]
      exact congrArg (fun φ => φ.hom) E.hom_inv_id)
    (by
      apply TauCeti.MonoidAlgebra.mapDomainBialgHom_injective (R := K)
      rw [MonoidAlgebra.mapDomainBialgHom_comp,
        TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
        TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
        MonoidAlgebra.mapDomainBialgHom_id]
      exact congrArg (fun φ => φ.hom) E.inv_hom_id)

/-- **The character group of a torus quotient is a lattice.** Over an algebraically closed
field, if the kernel of a surjective `π : L →ₐc[K] K[X]` cuts out a torus, then
`X ≃* Multiplicative (ULift (Fin n) →₀ ℤ)` for some `n`. -/
theorem exists_mulEquiv_of_torus {K : Type u} [Field K] [IsAlgClosed K]
    (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (HopfIdeal.kerOfSurjective π hπ))) :
    ∃ n : ℕ, Nonempty (X ≃* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) := by
  obtain ⟨n, ⟨e⟩⟩ :=
    (splitTorusCommHopfAlgProperty_iff K _).1 (torusCommHopfAlgProperty.split K _ hT)
  let e₁ := (ObjectProperty.ι (finiteTypeCommHopfAlgProperty K)).mapIso e
  let e₂ := (_root_.CommHopfAlgCat.ofHom π).quotientKerOfSurjectiveIso hπ
  exact ⟨n, ⟨(mulEquivOfMonoidAlgebraIso (e₁ ≪≫ e₂)).symm⟩⟩

/-- Freeness and finite rank of `Additive X` over `ℤ` transfer along an isomorphism with a
standard character lattice. -/
theorem free_finite_of_mulEquiv {X : Type*} [CommGroup X] {σ : Type*} [Finite σ]
    (e : X ≃* Multiplicative (σ →₀ ℤ)) :
    Module.Free ℤ (Additive X) ∧ Module.Finite ℤ (Additive X) := by
  let f : Additive X ≃ₗ[ℤ] (σ →₀ ℤ) := (MulEquiv.toAdditive e).toIntLinearEquiv
  exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩

/-- For a maximal torus `T = ker π` of a finite-type affine group over an algebraically
closed field, the character group `X` is free of finite rank. -/
theorem free_finite_of_isMaximalTorus {K : Type u} [Field K] [IsAlgClosed K]
    (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    Module.Free ℤ (Additive X) ∧ Module.Finite ℤ (Additive X) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_mulEquiv_of_torus L π hπ
    ((HopfIdeal.isMaximalTorus_iff K L.obj _).mp hT).1
  exact free_finite_of_mulEquiv e

/-- **generic cocharacter existence theorem + character lattice theorem composite.** For the finish-line data (algebraically closed `K`, finite-type `L`,
surjective `π : L →ₐc[K] K[X]` with maximal-torus kernel), the whole centralizer of the torus is
the whole dynamic Levi subgroup of some cocharacter: `C_G(T) = Z_G(λ)`. -/
theorem exists_cocharacter_centralizerHopfIdeal_eq_of_isMaximalTorus {K : Type u} [Field K]
    [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    ∃ ψ : X →* Multiplicative ℤ,
      BialgHom.centralizerHopfIdeal π =
        TauCeti.Cocharacter.leviDefiningHopfIdeal (cocharacterOf π ψ) := by
  obtain ⟨hfree, hfin⟩ := free_finite_of_isMaximalTorus L π hπ hT
  exact exists_cocharacter_centralizerHopfIdeal_eq π

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
