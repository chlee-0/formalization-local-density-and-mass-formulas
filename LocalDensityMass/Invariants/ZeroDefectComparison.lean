import LocalDensityMass.Invariants.DefectTermination

/-! Zero defect removes the entire old identity relation module. These are
cotangent comparisons, not algebra comparison isomorphisms or smoothness claims. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.IdentityRelationQuotient
variable {A M T : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup T]
  [Module A M] [Module A T]

/-- Literal quotient classes give bijectivity when their coordinate kernel is zero. -/
theorem bijective_of_coordinate_span_zero {I Z : Type} (b : Module.Basis I A M)
    (f : M →ₗ[A] T) (X : Set Z) (v : Z → M) (h : Conclusion f X v)
    (hz : Submodule.span A ((fun z => b.repr (v z)) '' X) = ⊥) :
    Function.Bijective f := by
  obtain ⟨e, he, _⟩ := h I b
  let eqv := ((Submodule.span A ((fun z => b.repr (v z)) '' X)).quotEquivOfEqBot hz).symm
  have hmap : f = (b.repr.trans (eqv.trans e)).toLinearMap := by
    ext x
    change f x = e (((Submodule.span A ((fun z => b.repr (v z)) '' X)).quotEquivOfEqBot hz).symm (b.repr x))
    rw [Submodule.quotEquivOfEqBot_symm_apply]
    exact (he x).symm
  rw [hmap]
  exact (b.repr.trans (eqv.trans e)).bijective

/-- A bijective comparison remains bijective after undoing a module equivalence. -/
theorem bijective_of_comp_equiv {N : Type*} [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] T) (e : N ≃ₗ[A] M)
    (hf : Function.Bijective (f.comp e.toLinearMap)) : Function.Bijective f := by
  have he : f = (f.comp e.toLinearMap).comp e.symm.toLinearMap := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [he]
  exact hf.comp e.symm.bijective

end LocalDensityMass.IdentityRelationQuotient

namespace LocalDensityMass.IdentityRelationQuotient
universe u
variable {A E T : Type u} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup T] [Module A T]
/-- Equal augmentations transport bijectivity of the map, not just dimensions. -/
theorem bijective_atPoint
    (ε η : E →ₐ[A] A) (h : ε = η)
    (f : AffineEtaleReduction.IdentityDifferential.Module E η →ₗ[A] T)
    (hf : Function.Bijective
      (f.comp (AffineEtaleReduction.IdentityDifferential.pointEquiv ε η h).toLinearMap)) :
    Function.Bijective f := by
  cases h
  simpa only [AffineEtaleReduction.IdentityDifferential.pointEquiv,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using hf
end LocalDensityMass.IdentityRelationQuotient

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E S R : Type u} [CommRing A] [CommRing E] [CommRing S] [CommRing R]
  [Algebra A E] [Algebra A S] [Algebra A R] [IsDomain A] [IsDiscreteValuationRing A]
variable {ι ρ σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
  (coeff : R →ₐ[A] S) {K : Type} (y : K → R) (x : K → E)
variable {T : Type u} [AddCommGroup T] [Module A T]

/-- The dual old-row identity and zero old length kill every old relation.
The quotient map is therefore bijective at the retained augmentation. -/
theorem old_bijective_of_zero_length (hπ : Irreducible π)
    (f : IdentityDifferential.Module E (oldCounit π g ε) →ₗ[A] T)
    (hs : RelationSandwichConclusion P π g c ε hε e coeff y x)
    (hq : IdentityRelationQuotient.Conclusion f Set.univ
      (fun i => IdentityDifferential.d E (oldCounit π g ε) (x i)))
    (hz : Module.length A (Submodule.torsion A T) = 0) :
    Function.Bijective f := by
  obtain ⟨hc, hH, hN, hR, hD⟩ := hs
  let b := blockBasis P π g c hc ε hε e
  let bold := oldBasis P π g c hc ε hε
  let H := Submodule.span A (Set.range (fun i => b.repr
    (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e)
      (coeff (y i)))))
  have hl := IdentityRelationQuotient.length_of_conclusion f _ _ hq bold
  rw [Set.image_univ, hR, ← PiRelationModule.scaled_map] at hl
  have hb := PiRelationModule.torsion_length_bound π hπ _ hD H H
    ⟨le_rfl, PiRelationModule.le_saturation π H⟩
  rw [hl, hz] at hb
  have hr : Module.finrank A H = 0 := by
    have hh : (Module.finrank A H : ℕ∞) ≤ 0 := le_trans le_add_self hb
    exact_mod_cast (le_antisymm hh zero_le)
  have hbot := PiRelationModule.rank_zero_eq_bot H hr
  have hrold : Submodule.span A (Set.range (fun i => bold.repr
      (IdentityDifferential.d E (oldCounit π g ε) (x i)))) = ⊥ := by
    rw [hR]
    change H.map (π • PiRelationModule.dualDiagonal π) = ⊥
    rw [hbot, Submodule.map_bot]
  apply IdentityRelationQuotient.bijective_of_coordinate_span_zero bold f _ _ hq
  simpa only [Set.image_univ] using hrold

/-- The paper’s proved entire counit equality preserves the bijective map. -/
theorem old_bijective_of_zero_length_atPoint (hπ : Irreducible π)
    (η : E →ₐ[A] A) (hη : oldCounit π g ε = η)
    (f : IdentityDifferential.Module E η →ₗ[A] T)
    (hs : RelationSandwichConclusion P π g c ε hε e coeff y x)
    (hq : IdentityRelationQuotient.Conclusion f Set.univ
      (fun i => IdentityDifferential.d E η (x i)))
    (hz : Module.length A (Submodule.torsion A T) = 0) : Function.Bijective f :=
  IdentityRelationQuotient.bijective_atPoint _ _ hη f
    (old_bijective_of_zero_length P π g c ε hε e coeff y x hπ _ hs
      (IdentityRelationQuotient.conclusion_point _ _ hη f Set.univ x hq) hz)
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
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

variable (u : Ambient G a c) (v : CoordinateAmbient G a c u)
  {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
  (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
  (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
    (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))

attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra



attribute [local instance] successorUBaseAlgebra successorFinalBaseAlgebra

variable (hu : IsUnit (chartCounit G a c hε u))
  (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
  (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
    (selectedFinalEquations G a c k u v j i) = π * z)
  (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
    (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
    (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
      (selectedFinalEquations G a c k u v j)).val
      (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)) cfull))))


variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)


/-- Zero old length makes the final old differential bijective.
The retained quotient and sandwich construct the proof. -/
def oldFinalDifferential_bijective_of_retained
    (h : RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hs : RelationSandwichConclusion G a c k F hk π hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hz : Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))) = 0) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  dsimp (config := { proj := false }) only [RetainedGlobalQuotientConclusion] at h
  obtain ⟨_, hold, _, hpoint⟩ := h
  exact @LiteralDividedPresentation.old_bijective_of_zero_length_atPoint A (Localization.Away v)
    (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _
    (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _
    _ _ _ _ _ _ _ _
    (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
    cfull ε hfull (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (Fin (oldKernelGeneratorCount G a c))
    (dividedKernelGenerators G a c k F π hπirr hkmax hk hr)
    (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
    (IdentityDifferential.Module B (counit (A := A) B)) _ _ hπirr
    (adaptedCounit G a c hε u hu v hvunit) hpoint
    (oldFinalDifferential G a c hε u v hu hvunit) hs
    (IdentityRelationQuotient.conclusion_range
      (oldFinalDifferential G a c hε u v hu hvunit) (oldKernelGenerators G a c)
      (fun x => IdentityDifferential.d (Localization.Away v)
        (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) hold) hz


/-- The constructed equivalence is the same final old differential on every vector. -/
def oldFinalCotangentEquiv_of_zero
    (h : RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hs : RelationSandwichConclusion G a c k F hk π hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hz : Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))) = 0) :=
  LinearEquiv.ofBijective (oldFinalDifferential G a c hε u v hu hvunit)
    (oldFinalDifferential_bijective_of_retained G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr h hs hz)

omit [Algebra.FiniteType A B] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The smooth ambient chart has a bijective identity comparison too. -/
theorem chartDifferential_bijective_of_final
    (hb : Function.Bijective (oldFinalDifferential G a c hε u v hu hvunit)) :
    Function.Bijective (chartDifferential G a c (counit (A := A) B) hε) :=
  IdentityRelationQuotient.bijective_of_comp_equiv
    (chartDifferential G a c (counit (A := A) B) hε)
    (adaptedCotangentEquiv G a c hε u hu v hvunit) hb

omit [Algebra.FiniteType A B] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Zero old length kills the entire final old differential relation span. -/
theorem oldFinalRelationSpan_zero
    (hb : Function.Bijective (oldFinalDifferential G a c hε u v hu hvunit)) :
    Submodule.span A ((fun x => IdentityDifferential.d (Localization.Away v)
      (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ''
        Set.range (oldKernelGenerators G a c)) = ⊥ := by
  rw [← oldFinalDifferential_kernel G a c hε u v hu hvunit]
  exact LinearMap.ker_eq_bot.mpr hb.1

omit [Algebra.FiniteType A B] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Every literal old relation differential vanishes, including empty families. -/
theorem oldFinalRelation_d_zero
    (hb : Function.Bijective (oldFinalDifferential G a c hε u v hu hvunit)) (i) :
    IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
      (oldRelationMap G a c u v (oldKernelGenerators G a c i)) = 0 := by
  apply (Submodule.mem_bot A).mp
  rw [← oldFinalRelationSpan_zero G a c hε u v hu hvunit hb]
  exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩

/-- All old vectors retain their literal images in the constructed comparison equivalence. -/
theorem oldFinalCotangentEquiv_apply
    (h : RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hs : RelationSandwichConclusion G a c k F hk π hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hz : Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))) = 0)
    (x : IdentityDifferential.Module (Localization.Away v)
      (adaptedCounit G a c hε u hu v hvunit)) :
    oldFinalCotangentEquiv_of_zero G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr h hs hz x =
      oldFinalDifferential G a c hε u v hu hvunit x := rfl

/-- The old comparisons and entire old relation span. -/
def OldComparisonConclusion : Prop :=
  Function.Bijective (oldFinalDifferential G a c hε u v hu hvunit) ∧
  Function.Bijective (chartDifferential G a c (counit (A := A) B) hε) ∧
  Submodule.span A ((fun x => IdentityDifferential.d (Localization.Away v)
    (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ''
    Set.range (oldKernelGenerators G a c)) = ⊥

/-- Zero-defect comparisons retain the same full-minor neighborhoods and maps. -/
def ZeroDefectComparisonNeighborhood : Prop :=
  AdaptedGlobalSquareNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr ∧
        GlobalDifferentialSquareConclusion G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull ∧
        RelationSandwichConclusion G a c k F hk π hπ hε u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr ∧
        OldComparisonConclusion G a c hε u v hu hvunit

/-- The retained rank bound and literal quotient classes construct the zero-defect comparisons. -/
theorem zeroDefectComparisonNeighborhood_of_sandwich
    (h : AdaptedRelationSandwichNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr)
    (hz : Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))) = 0) :
    ZeroDefectComparisonNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h.1
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hret, hsquare, hsand⟩ := h.2
  have hb := oldFinalDifferential_bijective_of_retained G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr hret hsand hz
  dsimp (config := { proj := false }) only [ZeroDefectComparisonNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    hret, hsquare, hsand, ?_⟩
  dsimp (config := { proj := false }) only [OldComparisonConclusion]
  refine ⟨hb, ?_, ?_⟩
  · exact chartDifferential_bijective_of_final G a c hε u v hu hvunit hb
  · exact oldFinalRelationSpan_zero G a c hε u v hu hvunit hb

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs bijective OLD cotangent comparisons at same retained witnesses. -/
theorem geometricDilatationStage_zeroDefectComparison
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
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
        ∃ hr : r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
            (SmoothCenterPresentation.finiteGenerators A B.carrier).1,
          Center.ZeroDefectComparisonNeighborhood G a c κ F D.reduction_surjective
            D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
            D.uniformizer_irreducible
            (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hr := by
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedRelationSandwich D m
  have hz' : Module.length A (Submodule.torsion A
      (identityDifferential (A := A) B.carrier)) = 0 := by
    rw [← L.geometricDilatationStage_identityDefect_coe D m, hz]
    rfl
  exact ⟨r, a, c, hε, hr, Center.zeroDefectComparisonNeighborhood_of_sandwich _ _ _ _ _ _ _ _ _ _ _ _ _ h hz'⟩



/-- Numerical termination constructs the old comparisons at every terminal stage. -/
def geometricDilatationStage_zeroDefectComparison_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_zeroDefectComparison D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
