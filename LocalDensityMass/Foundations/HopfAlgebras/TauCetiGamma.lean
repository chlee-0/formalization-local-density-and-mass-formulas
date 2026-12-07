import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Basic

/-! The global-sections–Spec triangle identifies the Mathlib and TauCeti
scalar map with the scalar map from the adjunction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TauCetiGamma
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [CommRing k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left]

/-- The Spec-preimage scalar map is the same adjunction scalar map. -/
theorem scalarMap :
    Spec.preimage (G.left.isoSpec.inv ≫ G.hom) =
      CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing G)) := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  apply (cancel_epi G.left.isoSpec.hom).mp
  rw [Iso.hom_inv_id_assoc, ComponentAffine.globalIso_structure]

/-- Direct imported Hopf structure on the whole global-section ring. -/
@[instance_reducible] def hopfAlgebra [GrpObj G] :
    HopfAlgebra k (NaiveOrthogonal.globalRing G) := by
  let e : G ≅ Over.mk G.hom := Over.isoMk (Iso.refl _) (by simp)
  letI : GrpObj (Over.mk G.hom) := GrpObj.ofIso e
  exact TauCeti.hopfAlgebraGamma G.hom

/-- Its algebra parent equals the algebra, including its scalar action. -/
theorem algebra_eq [GrpObj G] :
    (hopfAlgebra G).toBialgebra.toAlgebra = NaiveOrthogonal.globalAlgebra G := by
  apply Algebra.algebra_ext
  intro r
  change (Spec.fullyFaithful.preimage (G.left.isoSpec.inv ≫ G.hom)).unop.hom r =
    algebraMap k (NaiveOrthogonal.globalRing G) r
  have h : (Spec.fullyFaithful.preimage (G.left.isoSpec.inv ≫ G.hom)).unop =
      Spec.preimage (G.left.isoSpec.inv ≫ G.hom) := by
    apply Spec.map_injective
    exact (Spec.fullyFaithful.map_preimage _).trans (Spec.map_preimage _).symm
  rw [h, scalarMap]
  rfl

/-- The same group supplies this imported structure and scalar equality.
No Hopf or compatibility certificate is an input. -/
theorem exists_hopfAlgebra [GrpObj G] :
    ∃ H : HopfAlgebra k (NaiveOrthogonal.globalRing G),
      H.toBialgebra.toAlgebra = NaiveOrthogonal.globalAlgebra G :=
  ⟨hopfAlgebra G, algebra_eq G⟩

end LocalDensityMass.TauCetiGamma
