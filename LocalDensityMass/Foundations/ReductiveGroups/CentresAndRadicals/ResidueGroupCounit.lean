import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.FibreCoordinateGroup
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.BaseChangeHopfMatch

/-! # The pulled-back group counit is the base change

* `eq_baseChangeCounit` (generic): a `K`-algebra map `K ⊗[k] R → K` equal to `ofId ∘ εR` along
 `includeRight` is `baseChangeCounit εR`.
* `residueCounit_includeRight`, `residueCounit_eq`: for the pulled-back group
 `ResidueAffineGroup.groupObject (A := k) (k := K) S` on `affine (K ⊗[k] S)`, the extracted counit
 is `baseChangeCounit (counit S)` (from `ResidueAffineGroup.carrier_one` at the test algebra `K`;
 the counit is the coordinates of the identity point by definition).
* `fibreCoordinateAlgEquiv_counit_baseChange`: the counit of the
 global ring of the pulled-back group, transported along `fibreCoordinateAlgEquiv`, is
 `baseChangeCounit (counit S)`.

This is the counit analogue of base change of comultiplication and of the fibre group comparison base-change corollary. No reducedness,
finite type or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section Generic

variable {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]

/-- A `K`-algebra map `K ⊗[k] R → K` is the base change of `εR` once it agrees on `1 ⊗ r`. -/
theorem eq_baseChangeCounit (εR : R →ₐ[k] k) (ε : K ⊗[k] R →ₐ[K] K)
    (h : (ε.restrictScalars k).comp Algebra.TensorProduct.includeRight =
      (Algebra.ofId k K).comp εR) :
    ε = baseChangeCounit εR := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · rw [h]
    apply AlgHom.ext
    intro r
    simp [baseChangeCounit]

end Generic

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (S : Type u) [CommRing S] [Algebra k S]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) S)]
  (K : Type u) [Field K] [Algebra k K]

/-- The extracted counit of the pulled-back group restricts on
`1 ⊗ s` to the counit, followed by `k → K`. -/
theorem residueCounit_includeRight :
    letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) S
    ((LocalDensityMass.AffineEtaleReduction.counit (A := K) (K ⊗[k] S)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight =
      (Algebra.ofId k K).comp (LocalDensityMass.AffineEtaleReduction.counit (A := k) S) := by
  letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) S
  have h := LocalDensityMass.ResidueAffineGroup.carrier_one (A := k) (k := K) (T := K) S
  simp only [LocalDensityMass.ResidueAffineGroup.carrier] at h
  exact h

/-- The extracted counit of the pulled-back group on `K ⊗[k] S` is the base change
of the counit. -/
theorem residueCounit_eq :
    letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) S
    LocalDensityMass.AffineEtaleReduction.counit (A := K) (K ⊗[k] S) =
      baseChangeCounit (LocalDensityMass.AffineEtaleReduction.counit (A := k) S) := by
  letI := LocalDensityMass.ResidueAffineGroup.groupObject (A := k) (k := K) S
  exact eq_baseChangeCounit _ _ (residueCounit_includeRight (k := k) S K)

attribute [local instance] fibreGroupCentre fibreAffineCentre fibreCoordinateGroupCentre leftTensorGroupCentre

/-- The counit of the global ring of the pulled-back group (with
`AffineFieldFlat.coordinateGroup`), transported along `fibreCoordinateAlgEquiv`, is the base
change of the counit. -/
theorem fibreCoordinateAlgEquiv_counit_baseChange :
    (LocalDensityMass.AffineEtaleReduction.counit (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing
          (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))).comp
        (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom =
      baseChangeCounit (LocalDensityMass.AffineEtaleReduction.counit (A := k) S) := by
  rw [fibreCoordinateAlgEquiv_counit (k := k) S K]
  exact residueCounit_eq (k := k) S K

end

end LocalDensityMass.Foundations.ReductiveGroups
