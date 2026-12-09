import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialSquareMaps

noncomputable section
open TensorProduct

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

/-- Entire preceding quotient data at one witness, kept compact so its
scalar and point types are once. -/
def RetainedGlobalQuotientConclusion : Prop :=
        let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
        let εraw := AdaptedMinorLocalization.rawCounit A _ π
          (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
        letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenRing G a c k F π hπ u v j he cfull
        letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
        let f := successorRawMap G a c k F π hπ u v j he
        let εT := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
        let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        (@LiteralDividedPresentation.RelationKernelConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf
          (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
          (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) ∧
        IdentityRelationQuotient.Conclusion (oldFinalDifferential G a c hε u v hu hvunit)
          (Set.range (oldKernelGenerators G a c))
          (fun x => IdentityDifferential.d (Localization.Away v)
            (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ∧
        @CompleteJacobianChart.TargetQuotientConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π) (IdentityDifferential.Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) (successorCounit k F hk π hker hπ (B := B)))
          _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ _ _ P cfull εraw hfull f εT hf efull
          (dividedRelationMap G a c k F π hπ u v j he cfull)
          {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))}
          (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit) ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit

/-- All prior quotient data and the global differential square at same witnesses. -/
def AdaptedGlobalSquareNeighborhood : Prop :=
  AdaptedGlobalQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        GlobalDifferentialSquareConclusion G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull


/-- The paper’s previous global quotient witnesses derive the complete
module-map square, rather than supplying it as a certificate. -/
theorem adaptedGlobalSquareNeighborhood_of_quotient
    (h : AdaptedGlobalQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedGlobalSquareNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hrows, hold, hnew, hcounit⟩ := h.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  dsimp (config := { proj := false }) only [AdaptedGlobalSquareNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_⟩
  · dsimp (config := { proj := false }) only [RetainedGlobalQuotientConclusion]
    with_reducible exact ⟨hrows, hold, hnew, hcounit⟩
  · exact fullJacobian_globalDifferential_square G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives the global old-to-new square at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedGlobalDifferentialSquare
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
        ∃ hr : r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
            (SmoothCenterPresentation.finiteGenerators A B.carrier).1,
          Center.AdaptedGlobalSquareNeighborhood G a c κ F D.reduction_surjective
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedGlobalSuccessorCotangent D m
  exact ⟨r, a, c, hε, hr, Center.adaptedGlobalSquareNeighborhood_of_quotient _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩


omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The global map in the square is exactly the differential of the
recursive m-to-m+1 coefficient map and group counits. -/
theorem geometricDilatationStage_globalDifferential_literal
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Center.successorGlobalDifferential κ F D.reduction_surjective D.uniformizer
      D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (B := (L.geometricDilatationStage D m).carrier) =
    IdentityDifferential.map (L.geometricDilatationStage D m).carrier
      (counit (A := A) (L.geometricDilatationStage D m).carrier)
      (counit (A := A) (L.geometricDilatationStage D (m + 1)).carrier)
      (L.geometricDilatationStage_successorMap D m)
      (L.geometricDilatationStage_successorMap_counit D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

end LocalDensityMass.BasedLattice
