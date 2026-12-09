import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsBasic
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangCotangentCore

/-! Finite-type geometric points lift from entire prime-space images.
The equality retained is of full algebra maps, not component labels. No
reducedness, smoothness or finite-type hypothesis on the receiving base is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj


namespace LocalDensityMass.GeometricImagePoint
universe u
variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Algebra.FiniteType K R]

/-- Every closed prime is the whole kernel of a geometric algebra point. -/
theorem exists_point_of_closed (q : PrimeSpectrum R) (hq : IsClosed ({q} : Set (PrimeSpectrum R))) :
    ∃ ε : R →ₐ[K] K, prime ε = q := by
  letI : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hq
  let T := R ⧸ q.asIdeal
  letI : Field T := Ideal.Quotient.field q.asIdeal
  letI : Module.Finite K T := finite_of_finite_type_of_isJacobsonRing K T
  let τ : T →ₐ[K] K := IsAlgClosed.lift
  refine ⟨τ.comp (Ideal.Quotient.mkₐ K q.asIdeal), ?_⟩
  apply PrimeSpectrum.ext
  ext r
  change τ (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ r ∈ q.asIdeal
  change τ.toRingHom (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ r ∈ q.asIdeal
  rw [map_eq_zero_iff _ τ.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Every nonempty locally closed prime subset contains an entire geometric point. -/
theorem point_in_locallyClosed {Z : Set (PrimeSpectrum R)} (hZ : Z.Nonempty) (hZc : IsLocallyClosed Z) :
    ∃ ε : R →ₐ[K] K, prime ε ∈ Z := by
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨q, hqZ, hqc⟩ := nonempty_inter_closedPoints hZ hZc
  obtain ⟨ε, rfl⟩ := exists_point_of_closed (K := K) q hqc
  exact ⟨ε, hqZ⟩

/-- Whole open prime subsets are determined by geometric point membership, without reducedness. -/
theorem open_ext {U V : Set (PrimeSpectrum R)} (hU : IsOpen U) (hV : IsOpen V)
    (h : ∀ ε : R →ₐ[K] K, prime ε ∈ U ↔ prime ε ∈ V) : U = V := by
  apply Set.Subset.antisymm
  · intro q hq
    by_contra hqV
    obtain ⟨ε, hε⟩ := point_in_locallyClosed (K := K) (Z := U \ V) ⟨q, hq, hqV⟩
      (hU.isLocallyClosed.inter hV.isClosed_compl.isLocallyClosed)
    exact hε.2 ((h ε).mp hε.1)
  · intro q hq
    by_contra hqU
    obtain ⟨ε, hε⟩ := point_in_locallyClosed (K := K) (Z := V \ U) ⟨q, hq, hqU⟩
      (hV.isLocallyClosed.inter hU.isClosed_compl.isLocallyClosed)
    exact hε.2 ((h ε).mpr hε.1)
end LocalDensityMass.GeometricImagePoint

namespace LocalDensityMass.ScalarLang
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (κ : Type u) [Field κ] [Fintype κ]
variable (R : Type u) [CommRing R] [Algebra κ R] [GrpObj (affine (A := κ) R)]
variable (E : Type u) [Field E] [Algebra κ E] [IsAlgClosed E]
local instance imageRight : Algebra E (R ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance imageGroup : GrpObj (affine (A := E) (R ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) R E
variable [Algebra.FiniteType E (R ⊗[κ] E)]

/-- Full scheme orbit image at a geometric point, with an entire point preimage. -/
theorem orbit_image_iff_lift (x : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E))
    (ε : R ⊗[κ] E →ₐ[E] E) :
    GeometricImagePoint.prime ε ∈ Set.range (orbit κ R E x).left ↔
      ∃ ψ : R ⊗[κ] E →ₐ[E] E,
        ψ.comp (coordinates _ (orbit κ R E x)) = ε := by
  rw [← affineMap_coordinates (R ⊗[κ] E) (orbit κ R E x)]
  simp only [coordinates_affineMap]
  exact GeometricImagePoint.image_iff_lift
    (coordinates (R ⊗[κ] E) (orbit κ R E x)) ε

/-- Full Lang scheme image at a geometric point equals whole point lifting. -/
theorem lang_image_iff_lift (ε : R ⊗[κ] E →ₐ[E] E) :
    GeometricImagePoint.prime ε ∈ Set.range (lang κ R E).left ↔
      ∃ ψ : R ⊗[κ] E →ₐ[E] E, ψ.comp (coordinates _ (lang κ R E)) = ε := by
  rw [lang_eq_orbit_one]
  exact orbit_image_iff_lift κ R E 1 ε
end LocalDensityMass.ScalarLang
