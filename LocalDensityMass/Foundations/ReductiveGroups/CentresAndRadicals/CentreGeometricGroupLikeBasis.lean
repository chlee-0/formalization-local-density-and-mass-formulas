import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreBaseChangeBasis
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ResidueGroupCounit
import LocalDensityMass.Foundations.GroupCentres.ReductiveCentre

/-! # The geometric group-like basis predicate for the centre

* `geometricGroupLikeBasis_affine`: for an affine group `affine S` over a field `k`, if for
 every algebraically closed `K/k` the base change `K ⊗[k] S` has a `K`-basis of elements that are
 group-like for `baseChangeComul (comultiplication S)` and `baseChangeCounit (counit S)`, then
 the predicate `ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis (affine S)` holds
 ( `fibreCoordinateAlgEquiv`, base change of comultiplication/fibre group comparison and base change of the counit base-change identifications, centre quotient comparison basis
 transport over `K`).
* `centre_geometricGroupLikeBasis`: for an affine group `G` with finite-type global ring
 and the explicit premise that, for every algebraically closed `K/k`, every maximal torus of the
 base-changed group is self-centralizing (the conclusion of Milne 17.61(a); not proved
 here), the predicate `GeometricGroupLikeBasis (AffineCenter.centerObject G)` holds for
 the whole centre with `AffineCenter.centerGroup G`, in the exact form used by
 `ClassicalCriteria.ReductiveCentre.Criterion` (base-changed centre basis theorem at `S = AffineGroupCenter.Ring (globalRing G)`).

This does not prove `ClassicalCriteria.ReductiveCentre.Criterion`: finite type and the self-centralizing
premise for reductive groups remain. No reducedness or characteristic restriction is used;
nilpotents (e.g. `μ₂` in characteristic two) are kept.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

section Affine

variable {k : Type u} [Field k] (S : Type u) [CommRing S] [Algebra k S]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) S)]

attribute [local instance] fibreGroupCentre fibreAffineCentre fibreCoordinateGroupCentre leftTensorGroupCentre

/-- Group-like bases of every algebraically closed base change of the
coordinate ring give the geometric group-like basis predicate of the group. -/
theorem geometricGroupLikeBasis_affine
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
      ∃ (I : Type u) (c : Module.Basis I K (K ⊗[k] S)), ∀ i,
        baseChangeComul (K := K)
            (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S) (c i) =
              c i ⊗ₜ[K] c i ∧
          baseChangeCounit (K := K)
            (LocalDensityMass.AffineEtaleReduction.counit (A := k) S) (c i) = 1) :
    @LocalDensityMass.ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis k _
      (LocalDensityMass.AffineEtaleReduction.affine (A := k) S) inferInstance
      (inferInstanceAs (IsAffine (Spec _))) := by
  intro K _ _ _
  obtain ⟨I, c, hc⟩ := h K
  obtain ⟨d, hd⟩ := basis_groupLike_transport (k := K) _ _ _ _
    (fibreCoordinateAlgEquiv (k := k) S K)
    (fibreCoordinateAlgEquiv_comultiplication_baseChange (k := k) S K)
    (fibreCoordinateAlgEquiv_counit_baseChange (k := k) S K) c hc
  exact ⟨I, d, fun i => (hd i).1, fun i => (hd i).2⟩

end Affine

section Centre

attribute [local instance] LocalDensityMass.AffineGroupCenter.groupObject

variable {k : Type u} [Field k]

/-- Under finite type and the explicit 17.61(a)-shaped premise for every algebraically
closed base change, the whole centre of the affine group `G` satisfies the geometric group-like basis predicate, in the form used by `ClassicalCriteria.ReductiveCentre.Criterion`. -/
theorem centre_geometricGroupLikeBasis
    (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
    [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
    (hK : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
      letI : GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
          (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
        LocalDensityMass.AffineFieldFlat.coordinateGroup G
      MaximalTorusSelfCentralizing K
        (FiniteTypeCommHopfAlgCat.baseChange (K := K)
          (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))) :
    letI : GrpObj (LocalDensityMass.AffineCenter.centerObject G) :=
      LocalDensityMass.AffineCenter.centerGroup G
    letI : IsAffine (LocalDensityMass.AffineCenter.centerObject G).left :=
      inferInstanceAs (IsAffine (Spec _))
    LocalDensityMass.ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis
      (LocalDensityMass.AffineCenter.centerObject G) :=
  letI : GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
    LocalDensityMass.AffineFieldFlat.coordinateGroup G
  geometricGroupLikeBasis_affine (k := k)
    (LocalDensityMass.AffineGroupCenter.Ring (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G))
    (fun K _ _ _ => centreBaseChange_groupLikeBasis (k := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G) K (hK K))

end Centre

end

end LocalDensityMass.Foundations.ReductiveGroups
