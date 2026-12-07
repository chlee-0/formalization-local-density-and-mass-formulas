import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticActionScheme
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticRegularPair

/-! The quotient action pair over the quadratic scalar scheme. -/

noncomputable section

open CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u v

section Pair

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {B X Y G T : C}

private def firstPoint (B X : C) : B ⊗ (X ⊗ X) ⟶ B ⊗ X :=
  lift (fst _ _) (snd _ _ ≫ fst _ _)

private def secondPoint (B X : C) : B ⊗ (X ⊗ X) ⟶ B ⊗ X :=
  lift (fst _ _) (snd _ _ ≫ snd _ _)

private theorem pair_ext {f g : T ⟶ B ⊗ (X ⊗ X)}
    (hfirst : f ≫ firstPoint B X = g ≫ firstPoint B X)
    (hsecond : f ≫ secondPoint B X = g ≫ secondPoint B X) : f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [firstPoint, Category.assoc, lift_fst] using
      congrArg (fun h => h ≫ fst B X) hfirst
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [firstPoint, Category.assoc, lift_snd] using
        congrArg (fun h => h ≫ snd B X) hfirst
    · simpa only [secondPoint, Category.assoc, lift_snd] using
        congrArg (fun h => h ≫ snd B X) hsecond

private def mapPair (f : B ⊗ X ⟶ B ⊗ Y) : B ⊗ (X ⊗ X) ⟶ B ⊗ (Y ⊗ Y) :=
  lift (fst _ _) (lift (firstPoint B X ≫ f ≫ snd _ _) (secondPoint B X ≫ f ≫ snd _ _))

private theorem mapPair_first (f : B ⊗ X ⟶ B ⊗ Y) (h : f ≫ fst _ _ = fst _ _) :
    mapPair f ≫ firstPoint B Y = firstPoint B X ≫ f := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, firstPoint, lift_fst, mapPair, h]
  · simp only [Category.assoc, firstPoint, lift_snd, mapPair, lift_snd_assoc, lift_fst]

private theorem mapPair_second (f : B ⊗ X ⟶ B ⊗ Y) (h : f ≫ fst _ _ = fst _ _) :
    mapPair f ≫ secondPoint B Y = secondPoint B X ≫ f := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, secondPoint, lift_fst, mapPair, h]
  · simp only [Category.assoc, secondPoint, lift_snd, mapPair, lift_snd_assoc]

private def pairIso (e : B ⊗ X ≅ B ⊗ Y) (h : e.hom ≫ fst _ _ = fst _ _) :
    B ⊗ (X ⊗ X) ≅ B ⊗ (Y ⊗ Y) := by
  have hi : e.inv ≫ fst _ _ = fst _ _ := by
    rw [← h, Iso.inv_hom_id_assoc]
  refine ⟨mapPair e.hom, mapPair e.inv, ?_, ?_⟩
  · apply pair_ext
    · rw [Category.assoc, mapPair_first e.inv hi, ← Category.assoc, mapPair_first e.hom h,
        Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, mapPair_second e.inv hi, ← Category.assoc, mapPair_second e.hom h,
        Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply pair_ext
    · rw [Category.assoc, mapPair_first e.hom h, ← Category.assoc, mapPair_first e.inv hi,
        Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, mapPair_second e.hom h, ← Category.assoc, mapPair_second e.inv hi,
        Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]

private def productAction (B : C) (a : G ⊗ X ⟶ X) : G ⊗ (B ⊗ X) ⟶ B ⊗ X :=
  lift (snd _ _ ≫ fst _ _) ((𝟙 G ⊗ₘ snd B X) ≫ a)

@[reassoc]
private theorem actionPair_first (a : G ⊗ X ⟶ X) :
    scalarActionPair B a ≫ firstPoint B X = productAction B a := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, scalarActionPair, firstPoint, productAction, lift_fst,
      lift_snd, lift_snd_assoc]

@[reassoc]
private theorem actionPair_second (a : G ⊗ X ⟶ X) :
    scalarActionPair B a ≫ secondPoint B X = snd _ _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, scalarActionPair, secondPoint, lift_fst, lift_snd, lift_snd_assoc]

private theorem actionPair_square (a : G ⊗ X ⟶ X) (d : G ⊗ Y ⟶ Y)
    (e : B ⊗ X ≅ B ⊗ Y) (h : e.hom ≫ fst _ _ = fst _ _)
    (ha : productAction B a ≫ e.hom = (𝟙 G ⊗ₘ e.hom) ≫ productAction B d) :
    (𝟙 G ⊗ₘ e.hom) ≫ scalarActionPair B d =
      scalarActionPair B a ≫ (pairIso e h).hom := by
  change (𝟙 G ⊗ₘ e.hom) ≫ scalarActionPair B d = scalarActionPair B a ≫ mapPair e.hom
  apply pair_ext
  · simpa only [Category.assoc, actionPair_first, actionPair_first_assoc, mapPair_first e.hom h] using ha.symm
  · simp only [Category.assoc, actionPair_second, actionPair_second_assoc, mapPair_second e.hom h, tensorHom_snd]

private def transportActionPairIso (a : G ⊗ X ⟶ X) (d : G ⊗ Y ⟶ Y)
    (e : B ⊗ X ≅ B ⊗ Y) (h : e.hom ≫ fst _ _ = fst _ _)
    (ha : productAction B a ≫ e.hom = (𝟙 G ⊗ₘ e.hom) ≫ productAction B d)
    (regular : G ⊗ (B ⊗ X) ≅ B ⊗ (X ⊗ X))
    (hregular : regular.hom = scalarActionPair B a) :
    {i : G ⊗ (B ⊗ Y) ≅ B ⊗ (Y ⊗ Y) // i.hom = scalarActionPair B d} := by
  let domain := MonoidalCategory.tensorIso (Iso.refl G) e
  refine ⟨domain.symm ≪≫ (regular ≪≫ pairIso e h), ?_⟩
  apply (cancel_epi domain.hom).mp
  change domain.hom ≫ domain.inv ≫ regular.hom ≫ (pairIso e h).hom =
    domain.hom ≫ scalarActionPair B d
  rw [Iso.hom_inv_id_assoc, hregular]
  exact (actionPair_square a d e h ha).symm

end Pair

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "Bκ" => TwistRing τ ⊗[A] κ
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m

local instance quadraticPairIdentityRing : CommRing Q := inferInstance
local instance quadraticPairIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 800000 in
private def twistRestrictedQuadraticQuotientPairBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : GrpObj (affine (A := κ) Q) := (M).identityKernelGroup D m
  let c := @twistRestrictedQuadraticTrivializationScheme A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let laws := @twistRestrictedQuadraticTrivializationSchemeLaws A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let B := affine (A := κ) Bκ
  let G := affine (A := κ) Q
  let regular : G ⊗ (B ⊗ G) ≅ B ⊗ (G ⊗ G) :=
    twistRestrictedQuadraticRegularPair D L t m τ
  have hregular : regular.hom = scalarActionPair B μ[G] :=
    twistRestrictedQuadraticRegularPairHom D L t m τ
  fun hm hR =>
    let coaction := d hm hR
    let action := (affineTensorIso Q _).inv ≫ affineMap coaction
    let chart := c hm hR
    have hbase : chart.hom ≫ fst _ _ = fst _ _ := (laws hm hR).1
    have hequiv :
        productAction B μ[G] ≫ chart.hom =
          (𝟙 G ⊗ₘ chart.hom) ≫ productAction B action := (laws hm hR).2
    transportActionPairIso (B := B) (G := G) (X := G) μ[G] action chart hbase hequiv
      regular hregular

/-- The pair isomorphism over the quadratic scalars for the restricted quotient. -/
def twistRestrictedQuadraticQuotientPair :=
  let binding := @twistRestrictedQuadraticQuotientPairBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The forward map consists of the quotient action and the second point. -/
def twistRestrictedQuadraticQuotientPairHom :=
  let binding := @twistRestrictedQuadraticQuotientPairBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2

end LocalDensityMass.BasedLattice
