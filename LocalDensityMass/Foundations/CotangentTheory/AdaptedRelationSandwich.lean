import LocalDensityMass.Foundations.CotangentTheory.AdaptedRelationSaturation
import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialSquare

noncomputable section
open TensorProduct
attribute [local instance] Classical.propDecidable

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E S R : Type u} [CommRing A] [CommRing E] [CommRing S] [CommRing R]
  [Algebra A E] [Algebra A S] [Algebra A R]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
  (coeff : R →ₐ[A] S) {K : Type*} (y : K → R) (x : K → E)

variable [IsDomain A] (hπ : π ≠ 0)
variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (ηT : T →ₐ[A] A)
  (hf : ηT.comp f = ε)

include hπ in
/-- The point-value input is extracted from the same already proved
paired kernel conditions before concrete localization specialization. -/
theorem relationSandwichConclusion_of_kernelZero
    (h : DividedJacobianConclusion P π g c ε hε e f ηT hf x (fun i => coeff (y i)))
    (hy : ∀ i, CompleteJacobianChart.KernelValueDifferentialZero
      (presentation P.toPresentation π g) c e ε hε ηT f hf (coeff (y i))) :
    RelationSandwichConclusion P π g c ε hε e coeff y x :=
  relationSandwichConclusion P π g c ε hε e coeff y x hπ f ηT hf h
    (fun i => (hy i).1)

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

/-- Matching old/new coordinate relations at the retained full minor. -/
def RelationSandwichConclusion : Prop :=
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  @LiteralDividedPresentation.RelationSandwichConclusion A (Localization.Away v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _
    _ _ _ _ _ _ _ _
    (finalPolynomialPresentation G a c u v)
    π (selectedFinalEquations G a c k u v j) cfull ε hfull
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (Fin (oldKernelGeneratorCount G a c))
    (dividedKernelGenerators G a c k F π hπirr hkmax hk hr)
    (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))

/-- The retained data derive the sandwich and dual row identity, using
only scalar power equations and generator point values. -/
theorem relationSandwichConclusion_of_retained
    (h : RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr) :
    RelationSandwichConclusion G a c k F hk π hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  dsimp (config := { proj := false }) only [RetainedGlobalQuotientConclusion] at h
  obtain ⟨hrows, _, _, _⟩ := h
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  have hz := dividedRelation_kernel_transport G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull
  dsimp (config := { proj := false }) only [DividedRelationKernelTransport] at hz
  dsimp (config := { proj := false }) only [RelationSandwichConclusion]
  apply @LiteralDividedPresentation.relationSandwichConclusion_of_kernelZero A (Localization.Away v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _
    _ _ _ _ _ _ _ _
    (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
    cfull ε hfull (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (Fin (oldKernelGeneratorCount G a c))
    (dividedKernelGenerators G a c k F π hπirr hkmax hk hr)
    (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i)) _ hπ
    (SuccessorFinalOpen G a c k F π hπ u v) _ _
    (successorRawMap G a c k F π hπ u v j he)
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
    (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
    hrows.1
  intro i
  have hzpair := hz _ (dividedKernelGenerators_spec G a c k F π hπirr hkmax hk hr i).2
  simp only [rawPolynomialPresentation, ε] at hzpair ⊢
  exact hzpair


def AdaptedRelationSandwichNeighborhood : Prop :=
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
        RelationSandwichConclusion G a c k F hk π hπ hε u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr

/-- All relation inclusions are constructed at the same retained square witnesses. -/
theorem adaptedRelationSandwichNeighborhood_of_square
    (h : AdaptedGlobalSquareNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedRelationSandwichNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hret, hsquare⟩ := h.2
  dsimp (config := { proj := false }) only [AdaptedRelationSandwichNeighborhood]
  refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hret, hsquare, ?_⟩
  exact relationSandwichConclusion_of_retained G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr hret

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives the finite/saturated relation sandwich and dual row identity at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedRelationSandwich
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
          Center.AdaptedRelationSandwichNeighborhood G a c κ F D.reduction_surjective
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedGlobalDifferentialSquare D m
  exact ⟨r, a, c, hε, hr, Center.adaptedRelationSandwichNeighborhood_of_square _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩


end LocalDensityMass.BasedLattice
