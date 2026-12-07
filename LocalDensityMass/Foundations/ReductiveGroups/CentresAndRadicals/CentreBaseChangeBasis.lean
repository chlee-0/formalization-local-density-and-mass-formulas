import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.GeometricCentreBasis
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreQuotientHopfMatch
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.BaseChangeHopfMatch

/-! # A group-like basis of the base-changed centre ring

* `baseChange_groupLikeBasis_transport` (generic, Mathlib only): a `K`-basis of group-like
 elements of the base-change bialgebra `K ⊗[k] Q`, and an algebra isomorphism `e : Q ≃ₐ[k] T`
 intertwining the structure maps, give a `K`-basis of `K ⊗[k] T` whose elements are group-like
 for the base-changed maps `baseChangeComul δT`, `baseChangeCounit εT`.
* `nativeFT R`: the Hopf algebra `nativeHopfAlgCat R` of an affine group of finite
 type, bundled as a finite-type commutative Hopf algebra.
* `centreBaseChange_groupLikeBasis`: for an algebraically closed `K/k` and the explicit premise
 `MaximalTorusSelfCentralizing K (FiniteTypeCommHopfAlgCat.baseChange (nativeFT R))` (the
 conclusion of Milne 17.61(a) for the base-changed group; not proved here), the base change
 `K ⊗[k] AffineGroupCenter.Ring R` of the whole centre ring has a `K`-basis of elements
 that are group-like for the base change of the centre comultiplication and counit
 (group-like basis theorem basis, transported along `centreQuotientAlgEquiv`).

No reducedness or characteristic restriction is used; nilpotents (e.g. `μ₂` in characteristic two)
are kept.
-/

open CategoryTheory TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section Generic

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {Q T : Type u} [CommRing Q] [Bialgebra k Q] [CommRing T] [Algebra k T]

/-- A `K`-basis of group-like elements of the base-change bialgebra `K ⊗[k] Q`,
and an algebra isomorphism `e : Q ≃ₐ[k] T` intertwining the structure maps, give a `K`-basis of
`K ⊗[k] T` of group-like elements for the base-changed maps. -/
theorem baseChange_groupLikeBasis_transport
    (δT : T →ₐ[k] T ⊗[k] T) (εT : T →ₐ[k] k) (e : Q ≃ₐ[k] T)
    (hδ : δT.comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp (Bialgebra.comulAlgHom k Q))
    (hε : εT.comp e.toAlgHom = Bialgebra.counitAlgHom k Q)
    {I : Type u} (b : Module.Basis I K (K ⊗[k] Q)) (hb : ∀ i, IsGroupLikeElem K (b i)) :
    ∃ c : Module.Basis I K (K ⊗[k] T), ∀ i,
      baseChangeComul (K := K) δT (c i) = c i ⊗ₜ[K] c i ∧
        baseChangeCounit (K := K) εT (c i) = 1 := by
  have hb' : ∀ i, baseChangeComul (K := K) (Bialgebra.comulAlgHom k Q) (b i) = b i ⊗ₜ[K] b i ∧
      baseChangeCounit (K := K) (Bialgebra.counitAlgHom k Q) (b i) = 1 := by
    intro i
    rw [← comulAlgHom_baseChange, ← counitAlgHom_baseChange]
    exact ⟨(hb i).comul_eq_tmul_self, (hb i).counit_eq_one⟩
  exact basis_groupLike_transport _ _ _ _ (Algebra.TensorProduct.congr AlgEquiv.refl e)
    (baseChangeComul_congr _ _ e hδ) (baseChangeCounit_congr _ _ e hε) b hb'

end Generic

noncomputable section CoordinateAlgebra

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) R)]

attribute [local instance] LocalDensityMass.AffineGroupCenter.groupObject

/-- The Hopf algebra of an affine group of finite type, as a finite-type
commutative Hopf algebra. -/
noncomputable def nativeFT [Algebra.FiniteType k R] : FiniteTypeCommHopfAlgCat.{u, u} k :=
  ⟨nativeHopfAlgCat (k := k) R,
    (finiteTypeCommHopfAlgProperty_iff _).2 (inferInstanceAs (Algebra.FiniteType k R))⟩

/-- Under the explicit 17.61(a)-shaped premise for the base-changed group, the base
change of the whole centre ring has a `K`-basis of group-like elements for the base change
of the centre comultiplication and counit. -/
theorem centreBaseChange_groupLikeBasis [Algebra.FiniteType k R]
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : MaximalTorusSelfCentralizing K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) (nativeFT (k := k) R))) :
    ∃ (I : Type u) (c : Module.Basis I K (K ⊗[k] LocalDensityMass.AffineGroupCenter.Ring (k := k) R)),
      ∀ i,
        baseChangeComul (K := K)
            (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k)
              (LocalDensityMass.AffineGroupCenter.Ring (k := k) R)) (c i) = c i ⊗ₜ[K] c i ∧
          baseChangeCounit (K := K)
            (LocalDensityMass.AffineEtaleReduction.counit (A := k)
              (LocalDensityMass.AffineGroupCenter.Ring (k := k) R)) (c i) = 1 := by
  obtain ⟨c, hc⟩ := baseChange_groupLikeBasis_transport (K := K)
    (Q := TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra (nativeHopfAlgCat (k := k) R))
    (T := LocalDensityMass.AffineGroupCenter.Ring (k := k) R)
    (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k)
      (LocalDensityMass.AffineGroupCenter.Ring (k := k) R))
    (LocalDensityMass.AffineEtaleReduction.counit (A := k)
      (LocalDensityMass.AffineGroupCenter.Ring (k := k) R))
    (centreQuotientAlgEquiv (k := k) R)
    (centreQuotient_comultiplication (k := k) R) (centreQuotient_counit (k := k) R)
    (baseChangeCentreGroupLikeBasis (nativeFT (k := k) R) K hK)
    (fun g => by
      have h : IsGroupLikeElem K g.val := g.isGroupLikeElem_val
      rw [← baseChangeCentreGroupLikeBasis_apply (nativeFT (k := k) R) K hK g] at h
      exact h)
  exact ⟨_, c, hc⟩

end CoordinateAlgebra

end LocalDensityMass.Foundations.ReductiveGroups
