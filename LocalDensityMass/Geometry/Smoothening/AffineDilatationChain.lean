import LocalDensityMass.Geometry.Smoothening.AffineDilatationComparison

/-! Finite chains of geometric-center subgroup steps. The starting datum
is an affine group algebra. Every successor is the existing saturated
construction, not a supplied stage, comparison or termination certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.AffineEtaleReduction
open NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Finite-type affine group coordinates, with their given group law. -/
structure GroupAlgebra (A : Type u) [CommRing A] where
  carrier : Type u
  commRing : CommRing carrier
  algebra : @Algebra A carrier _ commRing.toSemiring
  finiteType : @Algebra.FiniteType A carrier _ commRing.toSemiring algebra
  group : @GrpObj (Over (Base (A := A))) _ _
    (letI := commRing; letI := algebra; affine (A := A) carrier)

attribute [instance] GroupAlgebra.commRing GroupAlgebra.algebra GroupAlgebra.finiteType GroupAlgebra.group

/-- Bundle the supplied algebra and group, without any stage assumptions. -/
def GroupAlgebra.ofRing (R : Type u) [CommRing R] [Algebra A R]
    [Algebra.FiniteType A R] [GrpObj (affine (A := A) R)] : GroupAlgebra A :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance⟩

namespace Chain
variable [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- One saturated subgroup step at the same geometric ideal contraction. -/
def step : GroupAlgebra A where
  carrier := Dilatation.Ring (A := A) G.carrier F k K π
  commRing := inferInstance
  algebra := inferInstance
  finiteType := inferInstance
  group := Dilatation.groupObject (A := A) G.carrier F k K hk π hker hπ

/-- The coordinate map of the successor. -/
def stepMap : G.carrier →ₐ[A] (step F k K hk π hker hπ G).carrier :=
  AffineDilatation.comparison A F G.carrier π (Dilatation.generators (A := A) G.carrier k K)

/-- The successor structure map is flat. -/
theorem step_flat : Flat (affine (A := A) (step F k K hk π hker hπ G).carrier).hom := by
  exact Dilatation.projection_flat (A := A) G.carrier F k K π

/-- The successor comparison has the proved group diagrams of the same step. -/
theorem stepMap_isMonHom : IsMonHom (affineMap (stepMap F k K hk π hker hπ G)) := by
  exact Dilatation.comparison_isMonHom (A := A) G.carrier F k K hk π hker hπ

/-- Each stage is constructed recursively from its predecessor's group. -/
def stage : ℕ → GroupAlgebra A
  | 0 => G
  | m + 1 => step F k K hk π hker hπ (stage m)

/-- Coordinates from the algebra to a finite stage. -/
def coordinateMap : (m : ℕ) → G.carrier →ₐ[A] (stage F k K hk π hker hπ G m).carrier
  | 0 => AlgHom.id A G.carrier
  | m + 1 => (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m)).comp (coordinateMap m)

/-- The comparison is the Spec map of the composed coordinates. -/
def comparison (m : ℕ) : affine (A := A) (stage F k K hk π hker hπ G m).carrier ⟶
    affine (A := A) G.carrier := affineMap (coordinateMap F k K hk π hker hπ G m)

@[simp] theorem comparison_zero : comparison F k K hk π hker hπ G 0 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of G.carrier)) = 𝟙 _
  exact Spec.map_id _

/-- Each finite comparison is the last-step comparison followed by its predecessor. -/
theorem comparison_succ (m : ℕ) : comparison F k K hk π hker hπ G (m + 1) =
    affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m)) ≫
      comparison F k K hk π hker hπ G m := by
  exact affineMap_comp _ _

/-- Finite chains preserve identity and product categorically. -/
theorem comparison_isMonHom (m : ℕ) : IsMonHom (comparison F k K hk π hker hπ G m) := by
  induction m with
  | zero =>
    rw [comparison_zero]
    change IsMonHom (𝟙 (affine (A := A) G.carrier))
    infer_instance
  | succ m ih =>
    rw [comparison_succ]
    letI := ih
    letI := stepMap_isMonHom F k K hk π hker hπ (stage F k K hk π hker hπ G m)
    change IsMonHom
      (affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m)) ≫
        comparison F k K hk π hker hπ G m)
    infer_instance

/-- The composed comparisons also preserve inverse. -/
theorem comparison_inv (m : ℕ) : GrpObj.inv ≫ comparison F k K hk π hker hπ G m =
    comparison F k K hk π hker hπ G m ≫ GrpObj.inv := by
  letI := comparison_isMonHom F k K hk π hker hπ G m
  exact GrpObj.inv_hom _

/-- Every positive stage has a flat structure morphism. -/
theorem stage_succ_flat (m : ℕ) :
    Flat (affine (A := A) (stage F k K hk π hker hπ G (m + 1)).carrier).hom :=
  step_flat F k K hk π hker hπ (stage F k K hk π hker hπ G m)

/-- If the initial group is flat, every constructed stage is flat. -/
theorem stage_flat (hG : Flat (affine (A := A) G.carrier).hom) (m : ℕ) :
    Flat (affine (A := A) (stage F k K hk π hker hπ G m).carrier).hom := by
  cases m with
  | zero => exact hG
  | succ m => exact stage_succ_flat F k K hk π hker hπ G m

/-- Composed comparisons remain injective on every flat scheme's points. -/
theorem comparison_flat_injective
    (X : NaiveOrthogonal.FlatGroup.LiftableReduction.DilatationGroup.FlatTest (A := A)) (m : ℕ) :
    Function.Injective (fun x : X.obj ⟶ affine (A := A) (stage F k K hk π hker hπ G m).carrier =>
      x ≫ comparison F k K hk π hker hπ G m) := by
  induction m with
  | zero =>
    change Function.Injective (fun x : X.obj ⟶ affine (A := A) G.carrier =>
      x ≫ comparison F k K hk π hker hπ G 0)
    intro x y h
    have hx : x ≫ comparison F k K hk π hker hπ G 0 = x :=
      (congrArg (fun f : affine (A := A) G.carrier ⟶ affine (A := A) G.carrier => x ≫ f)
        (comparison_zero F k K hk π hker hπ G)).trans (Category.comp_id x)
    have hy : y ≫ comparison F k K hk π hker hπ G 0 = y :=
      (congrArg (fun f : affine (A := A) G.carrier ⟶ affine (A := A) G.carrier => y ≫ f)
        (comparison_zero F k K hk π hker hπ G)).trans (Category.comp_id y)
    exact hx.symm.trans (h.trans hy)
  | succ m ih =>
    intro x y h
    apply Dilatation.comparisonPointsHom_injective (A := A)
      (stage F k K hk π hker hπ G m).carrier F k K hk π hker hπ X
    apply ih
    have hx := Dilatation.comparisonPointsHom_eq (A := A)
      (stage F k K hk π hker hπ G m).carrier F k K hk π hker hπ X x
    have hy := Dilatation.comparisonPointsHom_eq (A := A)
      (stage F k K hk π hker hπ G m).carrier F k K hk π hker hπ X y
    have hc : (x ≫ affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m))) ≫
        comparison F k K hk π hker hπ G m =
        (y ≫ affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m))) ≫
        comparison F k K hk π hker hπ G m := by
      have hx' : (x ≫ affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m))) ≫
          comparison F k K hk π hker hπ G m = x ≫ comparison F k K hk π hker hπ G (m + 1) :=
        (Category.assoc x _ _).trans
          (congrArg (fun f : affine (A := A) (stage F k K hk π hker hπ G (m + 1)).carrier ⟶
            affine (A := A) G.carrier => x ≫ f)
            (comparison_succ F k K hk π hker hπ G m).symm)
      have hy' : (y ≫ affineMap (stepMap F k K hk π hker hπ (stage F k K hk π hker hπ G m))) ≫
          comparison F k K hk π hker hπ G m = y ≫ comparison F k K hk π hker hπ G (m + 1) :=
        (Category.assoc y _ _).trans
          (congrArg (fun f : affine (A := A) (stage F k K hk π hker hπ G (m + 1)).carrier ⟶
            affine (A := A) G.carrier => y ≫ f)
            (comparison_succ F k K hk π hker hπ G m).symm)
      exact hx'.trans (h.trans hy'.symm)
    exact (congrArg (fun f : X.obj ⟶ affine (A := A) (stage F k K hk π hker hπ G m).carrier =>
      f ≫ comparison F k K hk π hker hπ G m) hx).trans
      (hc.trans (congrArg (fun f : X.obj ⟶ affine (A := A) (stage F k K hk π hker hπ G m).carrier =>
        f ≫ comparison F k K hk π hker hπ G m) hy).symm)

/-- Finite type remains the derived typeclass at every stage. -/
theorem stage_finiteType (m : ℕ) : Algebra.FiniteType A (stage F k K hk π hker hπ G m).carrier :=
  inferInstance

/-- The generic tensor isomorphisms compose along finite chains. -/
def genericRingEquiv : (m : ℕ) →
    G.carrier ⊗[A] F ≃+* (stage F k K hk π hker hπ G m).carrier ⊗[A] F
  | 0 => RingEquiv.refl _
  | m + 1 => (genericRingEquiv m).trans
      (Dilatation.genericRingEquiv (A := A)
        (stage F k K hk π hker hπ G m).carrier F k K π hπ)

open scoped TensorProduct
/-- The chain generic isomorphism is literal composed comparison on pure coordinates. -/
@[simp] theorem genericRingEquiv_tmul (m : ℕ) (r : G.carrier) (f : F) :
    genericRingEquiv F k K hk π hker hπ G m (r ⊗ₜ[A] f) =
      coordinateMap F k K hk π hker hπ G m r ⊗ₜ[A] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Dilatation.genericRingEquiv (A := A)
      (stage F k K hk π hker hπ G m).carrier F k K π hπ
      (genericRingEquiv F k K hk π hker hπ G m (r ⊗ₜ[A] f)) = _
    rw [ih, Dilatation.genericRingEquiv_tmul]
    rfl

section WholePoints
open IsLocalRing
variable [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable (hir : Irreducible π) (hr : RingHom.ker (algebraMap A k) = maximalIdeal A)

/-- Finite chains preserve the whole point groups of every finite étale target. -/
def etalePointsMulEquiv (m : ℕ) :
    letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    (affine (A := A) O ⟶ affine (A := A)
      (stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m).carrier) ≃*
      (affine (A := A) O ⟶ affine (A := A) G.carrier) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  let rec e : (m : ℕ) →
      (affine (A := A) O ⟶ affine (A := A)
        (stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m).carrier) ≃*
        (affine (A := A) O ⟶ affine (A := A) G.carrier)
    | 0 => MulEquiv.refl _
    | m + 1 => by
      let B := stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m
      letI : GrpObj (affine (A := A) (Dilatation.Ring (A := A) B.carrier F k (AlgebraicClosure k) π)) :=
        (step F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero B).group
      exact (Dilatation.etaleSchemePointsMulEquiv (A := A) B.carrier F k hk π hir hr).trans (e m)
  exact e m

/-- The whole finite-chain equivalence is the literal composed comparison. -/
theorem etalePointsMulEquiv_apply (m : ℕ) :
    letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    ∀ x : affine (A := A) O ⟶ affine (A := A)
      (stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m).carrier,
    etalePointsMulEquiv F k hk π G hir hr m x =
      x ≫ comparison F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  induction m with
  | zero => intro x; rw [comparison_zero]; exact (Category.comp_id x).symm
  | succ m ih =>
    intro x
    let B := stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m
    letI : GrpObj (affine (A := A) (Dilatation.Ring (A := A) B.carrier F k (AlgebraicClosure k) π)) :=
      (step F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero B).group
    change etalePointsMulEquiv F k hk π G hir hr m
      (Dilatation.etaleSchemePointsMulEquiv (A := A)
        (stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m).carrier
        F k hk π hir hr x) = _
    rw [ih, comparison_succ]
    change Dilatation.etaleSchemePointsEquiv (A := A) B.carrier F k π hir hr x ≫
      comparison F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m = _
    calc
      _ = (x ≫ Dilatation.comparisonOver (A := A) B.carrier F k (AlgebraicClosure k) π) ≫
          comparison F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m :=
        congrArg (fun f : affine (A := A) O ⟶ affine (A := A) B.carrier =>
          f ≫ comparison F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m)
          (Dilatation.etaleSchemePointsEquiv_apply (A := A) B.carrier F k π hir hr x)
      _ = _ := Category.assoc _ _ _

/-- Whole finite-chain comparison is natural along every finite étale target map. -/
theorem etalePointsMulEquiv_natural
    {U : Type u} [CommRing U] [Algebra A U] [Module.Finite A U] [Algebra.Etale A U]
    (φ : O →ₐ[A] U) (m : ℕ) :
    letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    ∀ x : affine (A := A) O ⟶ affine (A := A)
      (stage F k (AlgebraicClosure k) hk π (hr.trans hir.maximalIdeal_eq) hir.ne_zero G m).carrier,
    etalePointsMulEquiv F k hk π G hir hr m (affineMap φ ≫ x) =
      affineMap φ ≫ etalePointsMulEquiv F k hk π G hir hr m x := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  intro x
  simp only [etalePointsMulEquiv_apply, Category.assoc]
end WholePoints
end Chain
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Start the chain from the paper’s same first saturated affine group. -/
def geometricDilatationStage (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    AffineEtaleReduction.GroupAlgebra A := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  let G : AffineEtaleReduction.GroupAlgebra A := AffineEtaleReduction.GroupAlgebra.ofRing
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)
  exact AffineEtaleReduction.Chain.stage F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero G m

/-- Every positive stage has the derived flat structure morphism. -/
theorem geometricDilatationStage_succ_flat
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Flat (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D (m + 1)).carrier).hom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  exact AffineEtaleReduction.Chain.stage_succ_flat F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (AffineEtaleReduction.GroupAlgebra.ofRing
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) m
/-- The source first step is flat, so all its finite-chain stages are flat. -/
theorem geometricDilatationStage_flat
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Flat (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom := by
  cases m with
  | succ m => exact L.geometricDilatationStage_succ_flat D m
  | zero =>
      letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A (AlgebraicClosure κ) :=
        ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
      letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
      letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
      letI : IsScalarTower A κ (AlgebraicClosure κ) :=
        IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
      letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
        Ideal.Quotient.commRing _
      letI : GrpObj (AffineEtaleReduction.affine (A := A)
        (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
          L.geometricFullCenterDilatationGroup D
      exact FullDilatation.projection_flat L.gram F κ (AlgebraicClosure κ) D.uniformizer
end LocalDensityMass.BasedLattice
