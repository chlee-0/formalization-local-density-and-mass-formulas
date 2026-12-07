import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # A torus closed subgroup as the kernel of a surjection onto `K[X]`

Let `H` be a finite-type commutative Hopf algebra over a field `K` and `J` a Hopf ideal of `H`.

* `torusQuotientSurjection`: an isomorphism `e : K[G] ≅ H ⧸ J` of finite-type commutative Hopf
 algebras gives the bialgebra map `π : H → K[G]`, the quotient map followed by `e⁻¹`. It is
 surjective (`torusQuotientSurjection_surjective`) and its Hopf-ideal kernel is the whole `J`
 (`kerOfSurjective_torusQuotientSurjection`). No condition on `K` is needed.
* `exists_torusSurjection_of_torus`: over an algebraically closed `K`, every torus closed subgroup
 is split (TauCeti `torusCommHopfAlgProperty.split`), so there is a commutative group `X` and a
 surjective bialgebra map `π : H → K[X]` with `kerOfSurjective π = J`.
* `exists_torusSurjection_of_isMaximalTorus`: the same for a maximal torus `J`.
* `exists_isMaximalTorus_surjection`: some maximal torus has such a surjection
 (TauCeti `HopfIdeal.exists_isMaximalTorus`).

These are the surjectivity premises `π`, `hπ` of the group-like basis theorem
(`CentreGroupLikeBasis`), for `H.obj`. The containment
`kerOfSurjective π hπ ≤ centerDefiningIdeal` (`Z(G) ⊆ T`) is not proved here.
-/

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section General

variable {K : Type u} [Field K] (H : FiniteTypeCommHopfAlgCat.{u, u} K) (J : HopfIdeal K H)
  {G : FGCommGrpCat.{u}}
  (e : DiagonalizableGroup.coordinateRing K G ≅ FiniteTypeCommHopfAlgCat.quotient H J)

/-- The bialgebra map `H → K[G]`: the quotient map `H → H ⧸ J` followed by `e⁻¹`. -/
noncomputable def torusQuotientSurjection : H →ₐc[K] MonoidAlgebra K G :=
  FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H J ≫ e.inv)

theorem torusQuotientSurjection_apply (x : H) :
    torusQuotientSurjection H J e x =
      FiniteTypeCommHopfAlgCat.toBialgHom e.inv
        (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H J) x) :=
  rfl

theorem torusQuotientSurjection_surjective :
    Function.Surjective (torusQuotientSurjection H J e) := by
  have hinv : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) :=
    (ConcreteCategory.bijective_of_isIso e.inv).2
  have hq : Function.Surjective
      (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H J)) :=
    _root_.CommHopfAlgCat.mkQuotient_surjective H.obj J
  intro y
  obtain ⟨z, rfl⟩ := hinv y
  obtain ⟨x, rfl⟩ := hq z
  exact ⟨x, rfl⟩

/-- The Hopf-ideal kernel of `torusQuotientSurjection` is the whole Hopf ideal `J`. -/
theorem kerOfSurjective_torusQuotientSurjection :
    HopfIdeal.kerOfSurjective (torusQuotientSurjection H J e)
      (torusQuotientSurjection_surjective H J e) = J := by
  have hinj : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) :=
    (ConcreteCategory.bijective_of_isIso e.inv).1
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, torusQuotientSurjection_apply]
  constructor
  · intro h
    have hq : FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H J) x = 0 :=
      hinj (h.trans (map_zero (FiniteTypeCommHopfAlgCat.toBialgHom e.inv)).symm)
    exact (FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff H J x).1 hq
  · intro hx
    have hq := (FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff H J x).2 hx
    exact (congrArg (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) hq).trans
      (map_zero (FiniteTypeCommHopfAlgCat.toBialgHom e.inv))

end General

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] (H : FiniteTypeCommHopfAlgCat.{u, u} K)

/-- Over an algebraically closed field, a torus closed subgroup is the kernel of
a surjective bialgebra map onto a group algebra `K[X]`, as a whole Hopf ideal. -/
theorem exists_torusSurjection_of_torus {J : HopfIdeal K H}
    (hJ : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H J)) :
    ∃ (X : Type u) (_ : CommGroup X) (π : H →ₐc[K] MonoidAlgebra K X)
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = J := by
  obtain ⟨n, ⟨e⟩⟩ :=
    (splitTorusCommHopfAlgProperty_iff K _).1 (torusCommHopfAlgProperty.split K _ hJ)
  exact ⟨SplitTorus.characterGroup (ULift.{u} (Fin n)), inferInstance,
    torusQuotientSurjection H J e, torusQuotientSurjection_surjective H J e,
    kerOfSurjective_torusQuotientSurjection H J e⟩

/-- Over an algebraically closed field, a maximal torus is the kernel of a
surjective bialgebra map onto a group algebra `K[X]`, as a whole Hopf ideal. -/
theorem exists_torusSurjection_of_isMaximalTorus {J : HopfIdeal K H}
    (hJ : HopfIdeal.IsMaximalTorus K H.obj J) :
    ∃ (X : Type u) (_ : CommGroup X) (π : H →ₐc[K] MonoidAlgebra K X)
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = J :=
  exists_torusSurjection_of_torus H ((HopfIdeal.isMaximalTorus_iff K H.obj J).mp hJ).1

/-- Over an algebraically closed field, some maximal torus is the kernel of a
surjective bialgebra map onto a group algebra `K[X]`. -/
theorem exists_isMaximalTorus_surjection :
    ∃ (J : HopfIdeal K H) (X : Type u) (_ : CommGroup X) (π : H →ₐc[K] MonoidAlgebra K X)
      (hπ : Function.Surjective π),
      HopfIdeal.IsMaximalTorus K H.obj J ∧ HopfIdeal.kerOfSurjective π hπ = J := by
  obtain ⟨J, hJ⟩ := HopfIdeal.exists_isMaximalTorus H
  obtain ⟨X, hX, π, hπ, hker⟩ := exists_torusSurjection_of_isMaximalTorus H hJ
  exact ⟨J, X, hX, π, hπ, hJ, hker⟩

end AlgClosed

end LocalDensityMass.Foundations.ReductiveGroups
