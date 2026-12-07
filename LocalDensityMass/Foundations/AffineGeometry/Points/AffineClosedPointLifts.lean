import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleSurjectivity
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsBasic

/-! Closed points of an affine finite-type κ-scheme lift to κbar field
points through the same global ring and base-map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [Field k] (E : Over (Spec (CommRingCat.of k)))

/-- Every closed scheme point is the image of an κbar test point. -/
theorem closedPoint_lift [IsAffine E.left] [LocallyOfFiniteType E.hom]
    (x : E.left) (hx : IsClosed ({x} : Set E.left)) :
    ∃ (p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ E)
      (z : (AffineEtaleReduction.affine (A := k) (AlgebraicClosure k)).left), p.left z = x := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra.FiniteType k R := globalFiniteType E
  let e := globalIso E
  let q : PrimeSpectrum R := E.left.isoSpec.hom x
  have hqc : IsClosed ({q} : Set (PrimeSpectrum R)) := by
    have h := (Scheme.homeoOfIso E.left.isoSpec).isClosedMap {x} hx
    simp only [Set.image_singleton] at h
    exact h
  letI : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hqc
  let T := R ⧸ q.asIdeal
  letI : Field T := Ideal.Quotient.field _
  letI : Module.Finite k T := finite_of_finite_type_of_isJacobsonRing k T
  let σ : T →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let ε : R →ₐ[k] AlgebraicClosure k := σ.comp (Ideal.Quotient.mkₐ k q.asIdeal)
  let z : PrimeSpectrum (AlgebraicClosure k) := GeometricImagePoint.prime (AlgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
  have hz : PrimeSpectrum.comap ε.toRingHom z = q := by
    apply PrimeSpectrum.ext
    ext r
    change σ (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ r ∈ q.asIdeal
    change σ.toRingHom (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ r ∈ q.asIdeal
    rw [map_eq_zero_iff _ σ.injective,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨AffineEtaleReduction.affineMap ε ≫ e.inv,z,?_⟩
  apply (Scheme.homeoOfIso E.left.isoSpec).injective
  change E.left.isoSpec.hom (e.inv.left ((AffineEtaleReduction.affineMap ε).left z)) = _
  have he : e.inv.left ≫ E.left.isoSpec.hom = 𝟙 _ := by
    exact congrArg (fun f => f.left) e.inv_hom_id
  have hev := congrArg (fun f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) =>
    f ((AffineEtaleReduction.affineMap ε).left z)) he
  exact hev.trans hz
end LocalDensityMass.ComponentAffine
