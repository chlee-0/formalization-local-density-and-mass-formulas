import LocalDensityMass.Foundations.CotangentTheory.AdaptedSuccessorCounit

/-! Structured complementary coordinates on the full divided identity
open. The complete minor excludes new columns; its remaining old coordinates
and the divided variables reindex the augmented basis. -/
noncomputable section
namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E S : Type u} [CommRing A] [CommRing E] [CommRing S]
  [Algebra A E] [Algebra A S]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
variable (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (hc : ∀ r, ∃ z : ι, c r = Sum.inr z)

/-- Old polynomial coordinates outside the complete minor. -/
abbrev OldCoordinate := {z : ι // Sum.inr z ∉ Set.range c}

/-- The remaining old coordinate is genuinely complementary in the chart that
also retains the full-minor inverse equation. -/
def oldCoordinateIndex (z : OldCoordinate c) :
    ((Set.range (CompleteJacobianChart.presentation
      (presentation P.toPresentation π g) c).map)ᶜ : Set (Unit ⊕ (σ ⊕ ι))) := by
  refine ⟨Sum.inr (Sum.inr z.val), ?_⟩
  rintro ⟨r, hr⟩
  cases r with
  | inl r => cases hr
  | inr r =>
    change Sum.inr (c r) = Sum.inr (Sum.inr z.val) at hr
    exact z.property ⟨r, Sum.inr.inj hr⟩

/-- The complete complementary set is exactly divided variables plus the
remaining old coordinates; the inverse-minor variable is selected, not free. -/
def coordinateEquiv : (σ ⊕ OldCoordinate c) ≃
    ((Set.range (CompleteJacobianChart.presentation
      (presentation P.toPresentation π g) c).map)ᶜ : Set (Unit ⊕ (σ ⊕ ι))) :=
  Equiv.ofBijective
    (Sum.elim (newCoordinateIndex P π g c hc) (oldCoordinateIndex P π g c)) (by
      constructor
      · intro x y h
        cases x with
        | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))
          | inr z => cases (Sum.inr.inj (congrArg Subtype.val h))
        | inr z =>
          cases y with
          | inl i => cases (Sum.inr.inj (congrArg Subtype.val h))
          | inr w =>
            apply congrArg Sum.inr
            apply Subtype.ext
            exact Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
      · intro x
        rcases x with ⟨x, hx⟩
        cases x with
        | inl t => exact False.elim (hx ⟨Sum.inl t, rfl⟩)
        | inr x =>
          cases x with
          | inl i => exact ⟨Sum.inl i, Subtype.ext rfl⟩
          | inr z =>
            have hz : Sum.inr z ∉ Set.range c := by
              rintro ⟨r, hr⟩
              exact hx ⟨Sum.inr r, congrArg Sum.inr hr⟩
            exact ⟨Sum.inr ⟨z, hz⟩, Subtype.ext rfl⟩)

variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

/-- Reindex the proved full divided augmented basis by its old/new blocks. -/
def blockBasis : Module.Basis (σ ⊕ OldCoordinate c) A
    (IdentityDifferential.Module S
      (CompleteJacobianChart.transportedCounit _ c ε hε e)) :=
  (CompleteJacobianChart.transportedAugmentedBasis _ c ε hε e).reindex
    (coordinateEquiv P π g c hc).symm

omit [Fintype ι] in
theorem blockBasis_new (i : σ) :
    blockBasis P π g c hc ε hε e (Sum.inl i) =
      IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.generator A E π g i))) := by
  exact ((CompleteJacobianChart.transportedAugmentedBasis _ c ε hε e).reindex_apply
    (coordinateEquiv P π g c hc).symm (Sum.inl i)).trans
      (transportedAugmentedBasis_new P π g c hc ε hε e i)

omit [Fintype ι] in
theorem blockBasis_old (z : OldCoordinate c) :
    blockBasis P π g c hc ε hε e (Sum.inr z) =
      IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (P.val z.val)))) := by
  exact ((CompleteJacobianChart.transportedAugmentedBasis _ c ε hε e).reindex_apply
    (coordinateEquiv P π g c hc).symm (Sum.inr z)).trans
      (CompleteJacobianChart.transportedAugmentedBasis_apply _ c ε hε e
        (oldCoordinateIndex P π g c z))

omit [Fintype ι] in
/-- The selected integral equation is pi times its literal new basis vector. -/
theorem blockBasis_division (i : σ) :
    IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
      (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (g i)))) =
        π • blockBasis P π g c hc ε hε e (Sum.inl i) := by
  rw [blockBasis_new]
  exact transportedDifferential_division P π g c ε hε e i

omit [Fintype ι] in
/-- The integral-equation block has literal single pi coordinates. -/
theorem blockBasis_repr_division (i : σ) :
    (blockBasis P π g c hc ε hε e).repr
      (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (g i))))) =
      Finsupp.single (Sum.inl i) π := by
  classical
  rw [blockBasis_division P π g c hc ε hε e i, map_smul, Module.Basis.repr_self]
  simp

omit [Fintype ι] in
/-- The remaining old polynomial coordinates give the literal identity block. -/
theorem blockBasis_repr_old (z : OldCoordinate c) :
    (blockBasis P π g c hc ε hε e).repr
      (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (P.val z.val))))) =
      Finsupp.single (Sum.inr z) 1 := by
  classical
  rw [← blockBasis_old P π g c hc ε hε e z, Module.Basis.repr_self]

variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (εT : T →ₐ[A] A)
  (hf : εT.comp f = ε)

omit [Fintype ι] in
/-- The successor augmented map retains each new divided basis vector. -/
theorem successor_block_new (i : σ) :
    CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (blockBasis P π g c hc ε hε e (Sum.inl i)) =
        IdentityDifferential.d T εT (f (AffineDilatation.generator A E π g i)) := by
  rw [blockBasis_new P π g c hc ε hε e i]
  exact CompleteJacobianChart.successorDifferential_coefficient _ c ε hε f εT hf e _

omit [Fintype ι] in
/-- The same map retains the remaining literal old polynomial coordinates. -/
theorem successor_block_old (z : OldCoordinate c) :
    CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (blockBasis P π g c hc ε hε e (Sum.inr z)) =
        IdentityDifferential.d T εT (f (AffineDilatation.baseMap A E π g (P.val z.val))) := by
  rw [blockBasis_old P π g c hc ε hε e z]
  exact CompleteJacobianChart.successorDifferential_coefficient _ c ε hε f εT hf e _

omit [Fintype ι] in
/-- Selected integral equations have the same pi block under the map;
this is linearity and the divided relation, not cancellation. -/
theorem successor_block_division (i : σ) :
    IdentityDifferential.d T εT (f (AffineDilatation.baseMap A E π g (g i))) =
      π • CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
        (blockBasis P π g c hc ε hε e (Sum.inl i)) := by
  rw [← CompleteJacobianChart.successorDifferential_coefficient _ c ε hε f εT hf e,
    blockBasis_division P π g c hc ε hε e i, map_smul]

/-- Concrete old/new basis and coordinate laws on the same source/target
points. No assertion that the selected integral family is an old ambient basis. -/
def BlockConclusion : Prop :=
  CompleteJacobianChart.SuccessorConclusion (presentation P.toPresentation π g)
    c ε hε f εT hf e ∧
  ∃ hc : ∀ r, ∃ z : ι, c r = Sum.inr z,
    (∀ i, blockBasis P π g c hc ε hε e (Sum.inl i) =
      IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.generator A E π g i)))) ∧
    (∀ z : OldCoordinate c, blockBasis P π g c hc ε hε e (Sum.inr z) =
      IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (P.val z.val))))) ∧
    (∀ i, (blockBasis P π g c hc ε hε e).repr
      (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (g i))))) =
      Finsupp.single (Sum.inl i) π) ∧
    (∀ z : OldCoordinate c, (blockBasis P π g c hc ε hε e).repr
      (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
        (e (algebraMap _ _ (AffineDilatation.baseMap A E π g (P.val z.val))))) =
      Finsupp.single (Sum.inr z) 1) ∧
    (∀ i, CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (blockBasis P π g c hc ε hε e (Sum.inl i)) =
      IdentityDifferential.d T εT (f (AffineDilatation.generator A E π g i))) ∧
    (∀ z : OldCoordinate c, CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (blockBasis P π g c hc ε hε e (Sum.inr z)) =
      IdentityDifferential.d T εT (f (AffineDilatation.baseMap A E π g (P.val z.val)))) ∧
    (∀ i, IdentityDifferential.d T εT (f (AffineDilatation.baseMap A E π g (g i))) =
      π • CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
        (blockBasis P π g c hc ε hε e (Sum.inl i)))

omit [Fintype ι] in
/-- The augmented conclusion supplies the already-proved column exclusion;
all structured coordinates and successor blocks are constructed here. -/
theorem blockConclusion
    (h : AugmentedConclusion P π g c ε hε e) :
    BlockConclusion P π g c ε hε e f εT hf := by
  obtain ⟨hc, _, _, _, _⟩ := h.2
  exact ⟨CompleteJacobianChart.successorConclusion _ c ε hε f εT hf e, hc,
    blockBasis_new P π g c hc ε hε e,
    blockBasis_old P π g c hc ε hε e,
    blockBasis_repr_division P π g c hc ε hε e,
    blockBasis_repr_old P π g c hc ε hε e,
    successor_block_new P π g c hc ε hε e f εT hf,
    successor_block_old P π g c hc ε hε e f εT hf,
    successor_block_division P π g c hc ε hε e f εT hf⟩

end LocalDensityMass.LiteralDividedPresentation
namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A B]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
  fullJacobianCenterClosureTower
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
  fullJacobianDividedCommRing
  fullJacobianDividedAlgebra
attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Same witnesses retain the structured old/new augmented basis
and successor maps, together with the prior full ideals and smoothness. -/
def AdaptedBlockNeighborhood : Prop :=
  AdaptedSuccessorNeighborhood G a c k F hk π hker hπ hε ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
        (selectedFinalEquations G a c k u v j i) = π * z,
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    ∃ cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
        (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))),
      ∃ hfull : IsUnit (εraw (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))),
        ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
          AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
        letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenRing G a c k F π hπ u v j he cfull
        letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
        let f := successorRawMap G a c k F π hπ u v j he
        let εT := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
        let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
            FullJacobianOpen G a c k F π hπ u v j he cfull :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        (@LiteralDividedPresentation.BlockConclusion A (Localization.Away v)
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull))
          (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull efull f εT hf

theorem adaptedBlockNeighborhood_of_successor
    (h : AdaptedSuccessorNeighborhood G a c k F hk π hker hπ hε) :
    AdaptedBlockNeighborhood G a c k F hk π hker hπ hε := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, haug⟩ := h.1.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  exact ⟨h, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    (@LiteralDividedPresentation.blockConclusion A (Localization.Away v)
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull))
      (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
      cfull _ hfull efull
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      haug⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every recursive stage derives old/new cotangent coordinate blocks
on same full divided neighborhoods and their recursive successor maps. -/
theorem geometricDilatationStage_adaptedBlocks
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.AdaptedBlockNeighborhood G a c κ F D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedSuccessor D m
  exact ⟨r, a, c, hε, Center.adaptedBlockNeighborhood_of_successor G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε h⟩

end LocalDensityMass.BasedLattice
