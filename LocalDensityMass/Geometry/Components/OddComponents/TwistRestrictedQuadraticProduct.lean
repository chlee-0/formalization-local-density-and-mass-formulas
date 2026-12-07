import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticTrivialization
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentityQuotient
import LocalDensityMass.Geometry.Components.OddComponents.TwistAction
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Identify the quadratic receiving scheme with the scalar product. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private def affineQuadraticProduct {k B Q T : Type u}
    [Field k] [CommRing B] [CommRing Q] [CommRing T] [Nontrivial B]
    [Algebra k B] [Algebra k Q] [Algebra k T]
    (v : T →ₐ[k] B ⊗[k] Q) (w : B ⊗[k] T ≃ₐ[k] B ⊗[k] Q)
    (hw : ∀ b x, w (b ⊗ₜ[k] x) = (b ⊗ₜ[k] (1 : Q)) * v x) := by
  let e := AffineAdditiveTorsorScheme.affineIso k w ≪≫ affineTensorIso B T
  have hforward : (AffineAdditiveTorsorScheme.affineIso k w).hom =
      affineMap w.toAlgHom := by
    apply Over.OverMorphism.ext
    rfl
  have hB : w.toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] T) =
        (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] Q) := by
    apply AlgHom.ext
    intro b
    change w (b ⊗ₜ[k] (1 : T)) = b ⊗ₜ[k] (1 : Q)
    rw [hw, map_one, mul_one]
  have hX : w.toAlgHom.comp
      (Algebra.TensorProduct.includeRight : T →ₐ[k] B ⊗[k] T) = v := by
    apply AlgHom.ext
    intro x
    change w ((1 : B) ⊗ₜ[k] x) = v x
    rw [hw, ← Algebra.TensorProduct.one_def, one_mul]
  have hfst : e.hom ≫ fst _ _ =
      affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] Q) := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, affineTensorIso_fst, hforward, ← affineMap_comp, hB]
  have hsnd : e.hom ≫ snd _ _ = affineMap v := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, affineTensorIso_snd, hforward, ← affineMap_comp, hX]
  letI : Module.FaithfullyFlat k B := inferInstance
  let i : T →ₐ[k] B ⊗[k] T := Algebra.TensorProduct.includeRight
  have hi : i.toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.isStableUnderBaseChange k B T (B ⊗[k] T)
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hwff : w.toAlgHom.toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_bijective w.bijective
  have hv : v.toRingHom.FaithfullyFlat := by
    rw [← hX]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hi hwff
  have hcover : Flat (affineMap v).left ∧ Surjective (affineMap v).left :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom v.toRingHom)).mpr hv
  exact PProd.mk e (And.intro (And.intro hfst hsnd) hcover)

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quadraticProductIdentityRing : CommRing Q := inferInstance
local instance quadraticProductIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistRestrictedQuadraticProductBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : Module.FaithfullyFlat A (TwistRing τ) := twistRing_faithfullyFlat τ
  letI : Nontrivial Bκ := inferInstance
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let jmk := @twistDescendedIdentityQuotientEquivMk A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let w := @twistRestrictedQuadraticTrivialization A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let wmk := @twistRestrictedQuadraticTrivializationTmul A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let v := (twistFixed _).val.comp (j hm hR).toAlgHom
    affineQuadraticProduct v (w hm hR) (by
      intro b x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (wmk hm hR b y).trans <|
        congrArg ((b ⊗ₜ[κ] (1 : Q)) * ·) (jmk hm hR y).symm)

/-- The quadratic receiving scheme is the product of the quadratic
scalar scheme and the restricted descended scheme over κ. -/
def twistRestrictedQuadraticProduct :=
  let binding := @twistRestrictedQuadraticProductBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The product has the scalar and restricted-quotient projections. -/
def twistRestrictedQuadraticProductProjections :=
  let binding := @twistRestrictedQuadraticProductBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2.1

/-- The quadratic receiving map to the restricted quotient is flat
and surjective, by base change of the quadratic coefficient algebra. -/
def twistRestrictedQuadraticProductCover :=
  let binding := @twistRestrictedQuadraticProductBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2.2

end LocalDensityMass.BasedLattice
