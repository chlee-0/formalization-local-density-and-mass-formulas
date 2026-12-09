import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The nilradical reduction inclusion preserves dimension.
Existing coordinate and whole-scheme topology declarations are moved unchanged;
no group transfer, smoothness or finite-type/dimension certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.AffineGroupReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [GrpObj E]

abbrev Ring := NaiveOrthogonal.globalRing E ⧸ nilradical (NaiveOrthogonal.globalRing E)
abbrev object : Over (NaiveOrthogonal.Base (A := k)) := AffineEtaleReduction.affine (A := k) (Ring E)

def inclusion : object E ⟶ E :=
  AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ k (nilradical (NaiveOrthogonal.globalRing E))) ≫
    (ComponentAffine.globalIso E).inv

omit [Fintype k] [GrpObj E] in
/-- Reduction inclusion is closed on the whole affine scheme. -/
theorem inclusion_closed : IsClosedImmersion (inclusion E).left := by
  haveI : IsClosedImmersion (AffineEtaleReduction.affineMap
      (Ideal.Quotient.mkₐ k (nilradical (NaiveOrthogonal.globalRing E)))).left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  change IsClosedImmersion (_ ≫ _)
  infer_instance

omit [Fintype k] [GrpObj E] in
/-- The whole nilradical quotient covers every prime. -/
theorem inclusion_surjective : Surjective (inclusion E).left := by
  haveI : Surjective (AffineEtaleReduction.affineMap
      (Ideal.Quotient.mkₐ k (nilradical (NaiveOrthogonal.globalRing E)))).left :=
    ⟨(PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2⟩
  change Surjective (_ ≫ _)
  infer_instance

omit [Fintype k] [GrpObj E] in
/-- The inclusion, not an arbitrary set bijection, is a homeomorphism. -/
def inclusionHomeo : (object E).left ≃ₜ E.left := by
  letI := inclusion_closed E
  exact (inclusion E).left.isEmbedding.toHomeomorphOfSurjective
    (inclusion_surjective E).surj

omit [Fintype k] [GrpObj E] in
theorem inclusionHomeo_apply (x : (object E).left) :
    inclusionHomeo E x = (inclusion E).left x := rfl

omit [Fintype k] [GrpObj E] in
/-- Removing nilpotents preserves the dimension of the same affine
scheme, via its inclusion homeomorphism. -/
theorem dimension : topologicalKrullDim (object E).left = topologicalKrullDim E.left :=
  (inclusionHomeo E).isHomeomorph.topologicalKrullDim_eq _

omit [Fintype k] [GrpObj E] in
/-- Same nilradical quotient and Gamma ring dimensions agree;
no finite dimension or nonnegative-number assumption is used. -/
theorem coordinate_ringKrullDim : _root_.ringKrullDim (Ring E) =
    _root_.ringKrullDim (NaiveOrthogonal.globalRing E) := by
  have h := (E.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    E.left.isoSpec.hom).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Ring E)).symm.trans
    ((dimension E).trans h)

end LocalDensityMass.AffineGroupReduction

namespace LocalDensityMass.AffineReductionTopology
variable (R : Type u) [CommRing R]

/-- The coordinate nilradical quotient, without replacing R by Γ. -/
def nilradicalQuotientHomeo :
    (Spec (CommRingCat.of (R ⧸ nilradical R))) ≃ₜ (Spec (CommRingCat.of R)) := by
  let f : Spec (CommRingCat.of (R ⧸ nilradical R)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
  letI : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact f.isEmbedding.toHomeomorphOfSurjective
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2

/-- Its forward map is the quotient inclusion. -/
theorem nilradicalQuotientHomeo_apply (x : Spec (CommRingCat.of (R ⧸ nilradical R))) :
    nilradicalQuotientHomeo R x =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))) x := rfl

/-- Same quotient scheme dimension, including empty/zero-ring cases. -/
theorem nilradicalQuotient_dimension :
    topologicalKrullDim (Spec (CommRingCat.of (R ⧸ nilradical R))) =
      topologicalKrullDim (Spec (CommRingCat.of R)) :=
  (nilradicalQuotientHomeo R).isHomeomorph.topologicalKrullDim_eq _

/-- Same coordinate ring dimension, without finite/nonempty/purity premises. -/
theorem nilradicalQuotient_krullDim : ringKrullDim (R ⧸ nilradical R) = ringKrullDim R :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
    ((nilradicalQuotient_dimension R).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _))
end LocalDensityMass.AffineReductionTopology
