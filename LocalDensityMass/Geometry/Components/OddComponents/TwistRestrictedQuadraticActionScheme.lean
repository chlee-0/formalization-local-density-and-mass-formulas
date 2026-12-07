import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedQuotientLeftCoaction
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticProduct

/-! Read the placed coaction square on the quadratic receiving scheme. -/

noncomputable section

open CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u v

private theorem affineAction_comp_of_coaction_square
    {k H T U : Type u} [CommRing k] [CommRing H] [CommRing T] [CommRing U]
    [Algebra k H] [Algebra k T] [Algebra k U]
    (v : T →ₐ[k] U) (d : T →ₐ[k] H ⊗[k] T) (c : U →ₐ[k] H ⊗[k] U)
    (h : (Algebra.TensorProduct.map (AlgHom.id k H) v).comp d = c.comp v) :
    (affineTensorIso H U).inv ≫ affineMap c ≫ affineMap v =
      (𝟙 (affine (A := k) H) ⊗ₘ affineMap v) ≫ (affineTensorIso H T).inv ≫ affineMap d := by
  let f := Algebra.TensorProduct.map (AlgHom.id k H) v
  have hnat : (affineTensorIso H U).hom ≫ (𝟙 (affine (A := k) H) ⊗ₘ affineMap v) =
      affineMap f ≫ (affineTensorIso H T).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, Category.comp_id, affineTensorIso_fst,
        Category.assoc, affineTensorIso_fst, ← affineMap_comp]
      apply congrArg affineMap
      apply AlgHom.ext
      intro x
      simp only [f, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, affineTensorIso_snd,
        Category.assoc, affineTensorIso_snd, ← affineMap_comp, ← affineMap_comp]
      apply congrArg affineMap
      apply AlgHom.ext
      intro x
      simp only [f, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  apply (cancel_epi (affineTensorIso H U).hom).mp
  calc
    _ = affineMap c ≫ affineMap v := Iso.hom_inv_id_assoc _ _
    _ = affineMap (f.comp d) := by rw [← affineMap_comp, ← h]
    _ = affineMap f ≫ (affineTensorIso H T).hom ≫
        (affineTensorIso H T).inv ≫ affineMap d := by
      rw [affineMap_comp, Iso.hom_inv_id_assoc]
    _ = _ := by rw [← Category.assoc, ← hnat, Category.assoc]

private theorem affineScalarProjection
    {k H B J : Type u} [CommRing k] [CommRing H] [CommRing B] [CommRing J]
    [Algebra k H] [Algebra k B] [Algebra k J] (δ : J →ₐ[k] H ⊗[k] J) :
    let i : B →ₐ[k] B ⊗[k] J := Algebra.TensorProduct.includeLeft
    (affineTensorIso H (B ⊗[k] J)).inv ≫ affineMap (scalarLeftCoaction δ) ≫ affineMap i =
      snd _ _ ≫ affineMap i := by
  let i : B →ₐ[k] B ⊗[k] J := Algebra.TensorProduct.includeLeft
  let j : B ⊗[k] J →ₐ[k] H ⊗[k] (B ⊗[k] J) := Algebra.TensorProduct.includeRight
  have h : (scalarLeftCoaction δ).comp i = j.comp i := by
    apply AlgHom.ext
    intro b
    change scalarLeftCoaction δ (b ⊗ₜ[k] (1 : J)) = (1 : H) ⊗ₜ[k] (b ⊗ₜ[k] (1 : J))
    rw [scalarLeftCoaction_tmul, map_one, map_one, mul_one]
  change (affineTensorIso H (B ⊗[k] J)).inv ≫ affineMap (scalarLeftCoaction δ) ≫ affineMap i =
    snd _ _ ≫ affineMap i
  rw [← affineMap_comp, h, affineMap_comp, ← affineTensorIso_snd]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem productAction_square {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {G U B X : C}
    (e : U ⟶ B ⊗ X) (a : G ⊗ U ⟶ U) (d : G ⊗ X ⟶ X)
    (p : U ⟶ B) (q : U ⟶ X)
    (hp : e ≫ fst _ _ = p) (hq : e ≫ snd _ _ = q)
    (ha : a ≫ p = snd _ _ ≫ p) (hd : a ≫ q = (𝟙 G ⊗ₘ q) ≫ d) :
    a ≫ e = (𝟙 G ⊗ₘ e) ≫ lift (snd _ _ ≫ fst _ _) ((𝟙 G ⊗ₘ snd B X) ≫ d) := by
  have htensor : (𝟙 G ⊗ₘ e) ≫ (𝟙 G ⊗ₘ snd B X) = 𝟙 G ⊗ₘ q := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hq]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, tensorHom_snd_assoc, hp]
    exact ha
  · simp only [Category.assoc, lift_snd, hq]
    rw [← Category.assoc (𝟙 G ⊗ₘ e) (𝟙 G ⊗ₘ snd B X) d, htensor]
    exact hd

private theorem affineGroupMul_compare {k H : Type u}
    [CommRing k] [CommRing H] [Algebra k H]
    [GrpObj (affine (A := k) H)] :
    (affineTensorIso (A := k) H H).inv ≫
      affineMap (comultiplication (A := k) H) = μ[affine (A := k) H] := by
  let e := affineTensorIso (A := k) H H
  have he : e.hom = ComponentAffine.tensorComparison H := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (affineTensorIso_fst H H).trans (ComponentAffine.tensorComparison_fst H).symm
    · exact (affineTensorIso_snd H H).trans (ComponentAffine.tensorComparison_snd H).symm
  have hmul : e.hom ≫ μ[affine (A := k) H] =
      affineMap (comultiplication (A := k) H) := by
    rw [he]
    exact ComponentAffine.extracted_comultiplication (k := k) (B := H)
  exact (congrArg (fun f => e.inv ≫ f) hmul.symm).trans (Iso.inv_hom_id_assoc e _)

private theorem scalarLeftCoaction_comp_right
    {k B H : Type u} [CommRing k] [CommRing B] [CommRing H] [Algebra k B] [Algebra k H]
    (Δ : H →ₐ[k] H ⊗[k] H) :
    let j : H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.map (AlgHom.id k H) j).comp Δ =
      (scalarLeftCoaction (B := B) Δ).comp j := by
  dsimp only
  rw [scalarLeftCoaction, Algebra.TensorProduct.lift_comp_includeRight'] <;> rfl

set_option maxHeartbeats 800000 in
private theorem quadraticGroupProduct_equivariant {k B H : Type u}
    [CommRing k] [CommRing B] [CommRing H] [Algebra k B] [Algebra k H]
    [GrpObj (affine (A := k) H)] :
    let G := affine (A := k) H
    let e := affineTensorIso (A := k) B H
    let a := (affineTensorIso H (B ⊗[k] H)).inv ≫
      affineMap (scalarLeftCoaction (B := B) (comultiplication (A := k) H))
    a ≫ e.hom = (𝟙 G ⊗ₘ e.hom) ≫
      lift
        (snd G (affine (A := k) B ⊗ G) ≫ fst (affine (A := k) B) G)
        ((𝟙 G ⊗ₘ snd (affine (A := k) B) G) ≫ μ[G]) := by
  let G := affine (A := k) H
  let Δ : H →ₐ[k] H ⊗[k] H := comultiplication (A := k) H
  let i : B →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeRight
  let e := affineTensorIso (A := k) B H
  let a := (affineTensorIso H (B ⊗[k] H)).inv ≫ affineMap (scalarLeftCoaction (B := B) Δ)
  have hmul : (affineTensorIso (A := k) H H).inv ≫ affineMap Δ = μ[G] :=
    affineGroupMul_compare (k := k) (H := H)
  have hl : a ≫ affineMap i = snd _ _ ≫ affineMap i :=
    Eq.trans (Category.assoc (affineTensorIso H (B ⊗[k] H)).inv
      (affineMap (scalarLeftCoaction (B := B) Δ)) (affineMap i))
      (affineScalarProjection (k := k) (H := H) (B := B) (J := H) Δ)
  have hright : a ≫ affineMap j = (𝟙 G ⊗ₘ affineMap j) ≫ μ[G] :=
    Eq.trans (Category.assoc (affineTensorIso H (B ⊗[k] H)).inv
      (affineMap (scalarLeftCoaction (B := B) Δ)) (affineMap j))
      (Eq.trans (affineAction_comp_of_coaction_square j Δ
        (scalarLeftCoaction (B := B) Δ) (scalarLeftCoaction_comp_right (B := B) Δ))
        (congrArg (fun f => (𝟙 G ⊗ₘ affineMap j) ≫ f) hmul))
  exact productAction_square e.hom a μ[G] (affineMap i) (affineMap j)
    (affineTensorIso_fst B H) (affineTensorIso_snd B H) hl hright

private theorem equivariantTransition {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {G U V W : C}
    (e : U ≅ V) (f : U ≅ W)
    (a : G ⊗ U ⟶ U) (b : G ⊗ V ⟶ V) (d : G ⊗ W ⟶ W)
    (he : a ≫ e.hom = (𝟙 G ⊗ₘ e.hom) ≫ b)
    (hf : a ≫ f.hom = (𝟙 G ⊗ₘ f.hom) ≫ d) :
    b ≫ (e.symm ≪≫ f).hom = (𝟙 G ⊗ₘ (e.symm ≪≫ f).hom) ≫ d := by
  let c := e.symm ≪≫ f
  have h : e.hom ≫ c.hom = f.hom := by
    simp only [c, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have htensor : (𝟙 G ⊗ₘ e.hom) ≫ (𝟙 G ⊗ₘ c.hom) = 𝟙 G ⊗ₘ f.hom := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, h]
  change b ≫ c.hom = (𝟙 G ⊗ₘ c.hom) ≫ d
  apply (cancel_epi (𝟙 G ⊗ₘ e.hom)).mp
  calc
    _ = (a ≫ e.hom) ≫ c.hom := by rw [← Category.assoc, ← he]
    _ = a ≫ f.hom := by rw [Category.assoc, h]
    _ = (𝟙 G ⊗ₘ f.hom) ≫ d := hf
    _ = _ := by rw [← Category.assoc, htensor]

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quadraticActionIdentityRing : CommRing Q := inferInstance
local instance quadraticActionIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
/-- The map from the quadratic receiving scheme to the complement
quotient intertwines scalar-extended left multiplication and the descended action. -/
def twistRestrictedQuadraticActionSchemeEquivariant :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  letI : GrpObj (affine (A := κ) Q) := (M).identityKernelGroup D m
  let Δ := comultiplication (A := κ) Q
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let square := @twistDescendedQuotientLeftCoactionCompInclusion A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let v := (twistFixed _).val.comp (j hm hR).toAlgHom
    affineAction_comp_of_coaction_square v (d hm hR)
      (scalarLeftCoaction (B := Bκ) Δ) (square hm hR)

set_option maxHeartbeats 800000 in
/-- The quadratic splitting is equivariant for the action on the
restricted quotient and the trivial action on the scalar factor. -/
def twistRestrictedQuadraticProductEquivariant :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  letI : GrpObj (affine (A := κ) Q) := (M).identityKernelGroup D m
  let Δ := comultiplication (A := κ) Q
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let product := @twistRestrictedQuadraticProduct A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let projections := @twistRestrictedQuadraticProductProjections A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let equivariance := @twistRestrictedQuadraticActionSchemeEquivariant A F κ
    ringA domainA dvrA completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let p := affineMap (Algebra.TensorProduct.includeLeft : Bκ →ₐ[κ] Bκ ⊗[κ] Q)
    let q := affineMap ((twistFixed _).val.comp (j hm hR).toAlgHom)
    let a := (affineTensorIso Q (Bκ ⊗[κ] Q)).inv ≫ affineMap (scalarLeftCoaction Δ)
    let action := (affineTensorIso Q _).inv ≫ affineMap (d hm hR)
    let hq : a ≫ q = (𝟙 (affine (A := κ) Q) ⊗ₘ q) ≫ action := by
      exact Eq.trans
        (Category.assoc (affineTensorIso Q (Bκ ⊗[κ] Q)).inv
          (affineMap (scalarLeftCoaction Δ)) q)
        (equivariance hm hR)
    let e := (product hm hR).hom
    let hp : e ≫ fst _ _ = p := (projections hm hR).1
    let hproj : e ≫ snd _ _ = q := (projections hm hR).2
    let ha : a ≫ p = snd _ _ ≫ p := by
      simpa only [a, p, Category.assoc] using
        affineScalarProjection (k := κ) (H := Q) (B := Bκ) (J := Q) Δ
    productAction_square (G := affine (A := κ) Q) e a action p q hp hproj ha hq

/-- The receiving action fixes the quadratic scalar and acts by
left multiplication on the identity group factor. -/
def twistRestrictedQuadraticGroupProductEquivariant :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (affine (A := κ) Q) := (M).identityKernelGroup D m
  quadraticGroupProduct_equivariant (k := κ) (B := Bκ) (H := Q)

set_option maxHeartbeats 800000 in
private def twistRestrictedQuadraticTrivializationSchemeBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  let product := @twistRestrictedQuadraticProduct A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let projections := @twistRestrictedQuadraticProductProjections A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let hsource := twistRestrictedQuadraticGroupProductEquivariant D L t m τ
  let htarget := @twistRestrictedQuadraticProductEquivariant A F κ
    ringA domainA dvrA completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let e := affineTensorIso (A := κ) Bκ Q
    let f := product hm hR
    let c := e.symm ≪≫ f
    have hbase : c.hom ≫ fst _ _ = fst _ _ := by
      change (e.inv ≫ f.hom) ≫ fst _ _ = fst _ _
      have hprojection : f.hom ≫ fst _ _ = affineMap
          (Algebra.TensorProduct.includeLeft : Bκ →ₐ[κ] Bκ ⊗[κ] Q) :=
        (projections hm hR).1
      have hfirst : e.hom ≫ fst _ _ = affineMap
          (Algebra.TensorProduct.includeLeft : Bκ →ₐ[κ] Bκ ⊗[κ] Q) :=
        affineTensorIso_fst Bκ Q
      exact Eq.trans (Category.assoc e.inv f.hom (fst _ _))
        (Eq.trans (congrArg (fun z => e.inv ≫ z) (hprojection.trans hfirst.symm))
          (Iso.inv_hom_id_assoc e _))
    PProd.mk c (And.intro hbase (equivariantTransition e f _ _ _ hsource (htarget hm hR)))

/-- Compare the scalar product of the identity group with that of the
restricted quotient via the placed quadratic splitting. -/
def twistRestrictedQuadraticTrivializationScheme :=
  let binding := @twistRestrictedQuadraticTrivializationSchemeBinding A F κ
    ringA domainA dvrA completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The comparison fixes the scalar projection and intertwines the product actions of the group. -/
def twistRestrictedQuadraticTrivializationSchemeLaws :=
  let binding := @twistRestrictedQuadraticTrivializationSchemeBinding A F κ
    ringA domainA dvrA completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2

end LocalDensityMass.BasedLattice
