import LocalDensityMass.Foundations.LocalFields.DVRRelationLength
import LocalDensityMass.Foundations.CotangentTheory.AdaptedRelationSandwich

noncomputable section
open TensorProduct
attribute [local instance] Classical.propDecidable

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E S R : Type u} [CommRing A] [CommRing E] [CommRing S] [CommRing R]
  [Algebra A E] [Algebra A S] [Algebra A R] [IsDomain A] [IsDiscreteValuationRing A]
variable {ι ρ σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (ygen : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (ε : AffineDilatation.Presentation A E π ygen →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π ygen).val
    (bareMinor (presentation P.toPresentation π ygen) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π ygen) c ≃ₐ[A] S)
  (coeff : R →ₐ[A] S) {K : Type*} (y : K → R) (x : K → E)
variable {Told Tnew : Type u} [AddCommGroup Told] [Module A Told]
  [AddCommGroup Tnew] [Module A Tnew]
variable {T : Type u} [CommRing T] [Algebra A T]

/-- The same whole target quotient is consumed before specializing the length calculation to nested full-open augmentation modules. -/
theorem relationLengthConclusion_atTarget (hπ : Irreducible π)
    (ηold : E →ₐ[A] A) (hη : oldCounit π ygen ε = ηold)
    (hold : IdentityDifferential.Module E ηold →ₗ[A] Told)
    (f : AffineDilatation.Presentation A E π ygen →ₐ[A] T)
    (η : T →ₐ[A] A) (hf : η.comp f = ε)
    (g : IdentityDifferential.Module T η ≃ₗ[A] Tnew)
    (h : RelationSandwichConclusion P π ygen c ε hε e coeff y x)
    (hqold : IdentityRelationQuotient.Conclusion hold Set.univ
      (fun i => IdentityDifferential.d E ηold (x i)))
    (hqnew : CompleteJacobianChart.TargetQuotientConclusion
      (presentation P.toPresentation π ygen) c ε hε f η hf e coeff
      {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y)} g) :
    RelationLengthConclusion (Told := Told) (Tnew := Tnew) P π ygen c ε hε e coeff y :=
  relationLengthConclusion_atPoint P π ygen c ε hε e coeff y x hπ ηold hη hold
    (g.toLinearMap.comp (CompleteJacobianChart.successorDifferential
      (presentation P.toPresentation π ygen) c ε hε f η hf e)) h hqold hqnew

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


/-- Global quotient lengths at the same retained identity bases. -/
def RelationLengthConclusion : Prop :=
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  @LiteralDividedPresentation.RelationLengthConclusion A (Localization.Away v)
    (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _
    (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _
    _ _ _ _ _ _ _
    (finalPolynomialPresentation G a c u v) π (selectedFinalEquations G a c k u v j)
    cfull ε hfull (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (Fin (oldKernelGeneratorCount G a c))
    (dividedKernelGenerators G a c k F π hπirr hkmax hk hr)
    (IdentityDifferential.Module B (counit (A := A) B))
    (IdentityDifferential.Module
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B))) _ _ _ _

/-- The prior quotient and sandwich proofs derive the rank bound and
strict positive-defect decrease. No new length premise is supplied. -/
def relationLengthConclusion_of_retained
    (h : RetainedGlobalQuotientConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hs : RelationSandwichConclusion G a c k F hk π hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  dsimp (config := { proj := false }) only [RetainedGlobalQuotientConclusion] at h
  obtain ⟨_, hold, hnew, hpoint⟩ := h
  exact @LiteralDividedPresentation.relationLengthConclusion_atTarget A (Localization.Away v)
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
    (IdentityDifferential.Module B (counit (A := A) B))
    (IdentityDifferential.Module
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B))) _ _ _ _
    (SuccessorFinalOpen G a c k F π hπ u v) _ _ hπirr
    (adaptedCounit G a c hε u hu v hvunit) hpoint
    (oldFinalDifferential G a c hε u v hu hvunit)
    (successorRawMap G a c k F π hπ u v j he)
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
    (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
    (successorFinalCotangentEquiv G a c k F hk π hker hπ hε u v hu hvunit) hs
    (IdentityRelationQuotient.conclusion_range
      (oldFinalDifferential G a c hε u v hu hvunit) (oldKernelGenerators G a c)
      (fun x => IdentityDifferential.d (Localization.Away v)
        (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) hold)
    hnew

def AdaptedRelationLengthNeighborhood : Prop :=
  AdaptedRelationSandwichNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        RelationLengthConclusion G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr

/-- The rank bound and strict positive-defect decrease are constructed at the same retained square witnesses. -/
theorem adaptedRelationLengthNeighborhood_of_sandwich
    (h : AdaptedRelationSandwichNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedRelationLengthNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hret, hsquare, hsandwich⟩ := h.2
  dsimp (config := { proj := false }) only [AdaptedRelationLengthNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hret, hsquare, ?_⟩
  exact relationLengthConclusion_of_retained G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr hret hsandwich


/-- The entire global successor torsion length cannot increase. -/
theorem relationLengthConclusion_le
    (h : RelationLengthConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr) :
    Module.length A (Submodule.torsion A (IdentityDifferential.Module
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)))) ≤
      Module.length A (Submodule.torsion A (IdentityDifferential.Module B (counit (A := A) B))) := by
  dsimp (config := { proj := false }) only [RelationLengthConclusion,
    LiteralDividedPresentation.RelationLengthConclusion] at h
  obtain ⟨_, hb, _⟩ := h
  exact le_trans le_self_add hb

/-- Positive finite old defect gives strict decrease in the global successor. -/
theorem relationLengthConclusion_lt
    (h : RelationLengthConclusion G a c k F hk π hker hπ hε
      u v j he cfull hu hvunit hdiv hfull hπirr hkmax hr)
    (hp : 0 < Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))))
    (hf : Module.length A (Submodule.torsion A
      (IdentityDifferential.Module B (counit (A := A) B))) ≠ ⊤) :
    Module.length A (Submodule.torsion A (IdentityDifferential.Module
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (successorCounit k F hk π hker hπ (B := B)))) <
      Module.length A (Submodule.torsion A (IdentityDifferential.Module B (counit (A := A) B))) := by
  dsimp (config := { proj := false }) only [RelationLengthConclusion,
    LiteralDividedPresentation.RelationLengthConclusion] at h
  obtain ⟨_, _, hs⟩ := h
  exact (hs hp hf).2

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives the rank length bound and strict positive-defect decrease at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedRelationLength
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
          Center.AdaptedRelationLengthNeighborhood G a c κ F D.reduction_surjective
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
  exact ⟨r, a, c, hε, hr, Center.adaptedRelationLengthNeighborhood_of_sandwich _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩



/-- The literal recursive identity defect is nonincreasing, including zero defect. -/
theorem geometricDilatationStage_identityDefect_step_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    L.geometricDilatationStage_identityDefect D (m + 1) ≤
      L.geometricDilatationStage_identityDefect D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedRelationLength D m
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, _, _, hl⟩ := h.2
  have hb := Center.relationLengthConclusion_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl
  rw [L.geometricDilatationStage_globalSuccessorTorsionLength D m,
    ← L.geometricDilatationStage_identityDefect_coe D m] at hb
  exact_mod_cast hb

/-- Every positive defect strictly decreases under its same recursive step. -/
theorem geometricDilatationStage_identityDefect_step_lt
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hp : 0 < L.geometricDilatationStage_identityDefect D m) :
    L.geometricDilatationStage_identityDefect D (m + 1) <
      L.geometricDilatationStage_identityDefect D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hp' : 0 < Module.length A (Submodule.torsion A
      (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier)) := by
    rw [← L.geometricDilatationStage_identityDefect_coe D m]
    exact_mod_cast hp
  have hf : Module.length A (Submodule.torsion A
      (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier)) ≠ ⊤ := by
    rw [← L.geometricDilatationStage_identityDefect_coe D m]
    exact ENat.coe_ne_top _
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedRelationLength D m
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, _, _, hl⟩ := h.2
  have hb := Center.relationLengthConclusion_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hp' hf
  rw [L.geometricDilatationStage_globalSuccessorTorsionLength D m,
    ← L.geometricDilatationStage_identityDefect_coe D m] at hb
  exact_mod_cast hb

end LocalDensityMass.BasedLattice
