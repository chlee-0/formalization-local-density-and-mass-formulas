import LocalDensityMass.Geometry.Smoothening.AdaptedOldCotangentBasis
import LocalDensityMass.Geometry.Kernel.SchemeKernel.FiniteDividedKernel

/-! Pi-squared old-kernel equations in the same adapted identity bases.
Cancellation is in the base scalars, never in a differential module. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.DiagonalBasisCoordinates
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {I : Type*}

/-- Basis-vector laws determine coordinates on the entire module. -/
theorem apply (b : Module.Basis I A M) (b' : Module.Basis I A N)
    (f : M →ₗ[A] N) (d : I → A) (hf : ∀ i, f (b i) = d i • b' i)
    (x : M) (i : I) : b'.repr (f x) i = d i * b.repr x i := by
  classical
  have h : (b'.coord i).comp f = d i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, hf, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst j
      rfl
    · simp
  exact LinearMap.congr_fun h x

end LocalDensityMass.DiagonalBasisCoordinates
namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι)) (hc : ∀ r, ∃ z : ι, c r = Sum.inr z)
variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
variable {S : Type u} [CommRing S] [Algebra A S]
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

include hc in
/-- The coefficient differential has the literal diagonal law on ALL vectors. -/
theorem oldDifferential_coordinate (x : IdentityDifferential.Module E (oldCounit π g ε))
    (z : σ ⊕ OldCoordinate c) :
    (blockBasis P π g c hc ε hε e).repr (oldDifferential P π g c ε hε e x) z =
      Sum.elim (fun _ => π) (fun _ => 1) z * (oldBasis P π g c hc ε hε).repr x z := by
  apply DiagonalBasisCoordinates.apply
  intro w
  cases w with
  | inl i => exact oldDifferential_selected P π g c hc ε hε e i
  | inr z => simpa using oldDifferential_old P π g c hc ε hε e z

omit [Fintype ι] in
/-- Differentiating a real pi-squared coefficient equation uses no cancellation. -/
theorem oldDifferential_square (x : E) (y : S)
    (hxy : oldComparison P π g c e x = algebraMap A S π ^ 2 * y) :
    oldDifferential P π g c ε hε e (IdentityDifferential.d E (oldCounit π g ε) x) =
      π ^ 2 • IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) y := by
  rw [oldDifferential, IdentityDifferential.map_d, hxy, ← map_pow, ← Algebra.smul_def]
  exact IdentityDifferential.d_smul S _ _ _

variable [IsDomain A] (hπ : π ≠ 0)

include hc hπ in
/-- Selected old Jacobian coordinates are pi times the divided coordinates.
The cancellation here takes place only in A. -/
theorem divided_coordinate_selected (x : E) (y : S)
    (hxy : oldComparison P π g c e x = algebraMap A S π ^ 2 * y) (i : σ) :
    (oldBasis P π g c hc ε hε).repr (IdentityDifferential.d E (oldCounit π g ε) x) (Sum.inl i) =
      π * (blockBasis P π g c hc ε hε e).repr
        (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) y) (Sum.inl i) := by
  have h := oldDifferential_coordinate P π g c hc ε hε e
    (IdentityDifferential.d E (oldCounit π g ε) x) (Sum.inl i)
  rw [oldDifferential_square P π g c ε hε e x y hxy] at h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Sum.elim_inl] at h
  apply mul_left_cancel₀ hπ
  simpa only [pow_two, mul_assoc] using h.symm

include hc in
omit [IsDomain A] in
/-- Remaining old Jacobian coordinates retain pi squared without cancellation. -/
theorem divided_coordinate_old (x : E) (y : S)
    (hxy : oldComparison P π g c e x = algebraMap A S π ^ 2 * y) (z : OldCoordinate c) :
    (oldBasis P π g c hc ε hε).repr (IdentityDifferential.d E (oldCounit π g ε) x) (Sum.inr z) =
      π ^ 2 * (blockBasis P π g c hc ε hε e).repr
        (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) y) (Sum.inr z) := by
  have h := oldDifferential_coordinate P π g c hc ε hε e
    (IdentityDifferential.d E (oldCounit π g ε) x) (Sum.inr z)
  rw [oldDifferential_square P π g c ε hε e x y hxy] at h
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Sum.elim_inr, one_mul] using h.symm


variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (εT : T →ₐ[A] A)
  (hf : εT.comp f = ε)

/-- Jacobian rows are coordinates of differentials in the basis. -/
def identityJacobian {R : Type u} [CommRing R] [Algebra A R] (η : R →ₐ[A] A)
    {I K : Type*} (b : Module.Basis I A (IdentityDifferential.Module R η)) (x : K → R) :
    Matrix K I A := fun i z => b.repr (IdentityDifferential.d R η (x i)) z

/-- Finite old/divided rows have pi/pi-squared blocks and retain the same successor differential. -/
def DividedJacobianConclusion {K : Type*} (x : K → E) (y : K → S) : Prop :=
  OldBasisConclusion P π g c ε hε e f εT hf ∧
  ∃ hc : ∀ r, ∃ z : ι, c r = Sum.inr z,
    (∀ i z, identityJacobian (oldCounit π g ε) (oldBasis P π g c hc ε hε) x i z =
      Sum.elim (fun _ => π) (fun _ => π ^ 2) z *
        identityJacobian (CompleteJacobianChart.transportedCounit _ c ε hε e)
          (blockBasis P π g c hc ε hε e) y i z) ∧
    (∀ i, CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (oldDifferential P π g c ε hε e (IdentityDifferential.d E (oldCounit π g ε) (x i))) =
      π ^ 2 • CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
        (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) (y i)))

include hπ in
/-- Both blocks follow from real coefficient equations, cancelling only in the domain scalars. -/
theorem dividedJacobianConclusion {K : Type*} (x : K → E) (y : K → S)
    (hxy : ∀ i, oldComparison P π g c e (x i) = algebraMap A S π ^ 2 * y i)
    (h : OldBasisConclusion P π g c ε hε e f εT hf) :
    DividedJacobianConclusion P π g c ε hε e f εT hf x y := by
  obtain ⟨hc, _⟩ := h.2
  refine ⟨h, hc, ?_, ?_⟩
  · intro i z
    cases z with
    | inl z => exact divided_coordinate_selected P π g c hc ε hε e hπ (x i) (y i) (hxy i) z
    | inr z => exact divided_coordinate_old P π g c hc ε hε e (x i) (y i) (hxy i) z
  · intro i
    rw [oldDifferential_square P π g c ε hε e (x i) (y i) (hxy i), map_smul]

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.LocalizedRelationCoordinates
variable (A R : Type*) [CommRing A] [CommRing R] [Algebra A R]

/-- The coefficient map through three literal localizations, with canonical scalars. -/
def coefficient (u : R) (v : Localization.Away u) (w : Localization.Away v) :
    R →ₐ[A] Localization.Away w :=
  (IsScalarTower.toAlgHom A (Localization.Away v) (Localization.Away w)).comp
    ((IsScalarTower.toAlgHom A (Localization.Away u) (Localization.Away v)).comp
      (IsScalarTower.toAlgHom A R (Localization.Away u)))

end LocalDensityMass.LocalizedRelationCoordinates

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
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))


variable (u : Ambient G a c) (v : CoordinateAmbient G a c u)
  {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
  (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
  (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
    (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))
/-- The old equations enter the same final integral ambient. -/
def oldRelationMap : Ambient G a c →ₐ[A] Localization.Away v :=
  (IsScalarTower.toAlgHom A (CoordinateAmbient G a c u) (Localization.Away v)).comp
    (IsScalarTower.toAlgHom A (Ambient G a c) (CoordinateAmbient G a c u))

/-- The divided equations enter the same full-minor open through all three localizations. -/
def dividedRelationMap :
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  DividedAmbient G a c k F π →ₐ[A]
    FullJacobianOpen G a c k F π hπ u v j he cfull := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  exact LocalizedRelationCoordinates.coefficient A (DividedAmbient G a c k F π)
    (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) u)
    (dividedFinalDenominator G a c k F π hπ u v)
    (selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)
        (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
          (selectedFinalEquations G a c k u v j)).val
          (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
            (selectedFinalEquations G a c k u v j)) cfull))))

omit [Algebra.FiniteType A B] [Fintype k] in
/-- All old coefficients agree through the selected/full divided equivalence. -/
theorem oldRelationMap_coefficient (x : Ambient G a c) :
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  (@LiteralDividedPresentation.oldComparison A (Localization.Away v) _ _ _
    _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
    π (selectedFinalEquations G a c k u v j) cfull
    (FullJacobianOpen G a c k F π hπ u v j he cfull)
    (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
    (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)).toFun
    (oldRelationMap G a c u v x) =
  dividedRelationMap G a c k F π hπ u v j he cfull
    (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  have hraw := fullJacobianEquiv_coefficient G a c k F π hπ u v j he cfull
    (AffineDilatation.baseMap A (Localization.Away v) π (selectedFinalEquations G a c k u v j)
      (oldRelationMap G a c u v x))
  have hs := selectedFinalEquiv_coefficient G a c k F π hπ u v j he (oldRelationMap G a c u v x)
  have hf := fullFinalEquiv_coefficient G a c k F π hπ u v x
  let q : FullDividedFinal G a c k F π hπ u v →+*
      FullJacobianOpen G a c k F π hπ u v j he cfull := by
    unfold FullJacobianOpen
    exact algebraMap _ _
  exact hraw.trans (congrArg q (hs.trans hf))

omit [Algebra.FiniteType A B] [Fintype k] in
/-- Every retained pi-squared equation is transported literally to the final open. -/
theorem dividedRelationMap_square (x : Ambient G a c) (y : DividedAmbient G a c k F π)
    (hxy : AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x =
      algebraMap A (DividedAmbient G a c k F π) π ^ 2 * y) :
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  (@LiteralDividedPresentation.oldComparison A (Localization.Away v) _ _ _
    _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
    π (selectedFinalEquations G a c k u v j) cfull
    (FullJacobianOpen G a c k F π hπ u v j he cfull)
    (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
    (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)).toFun
    (oldRelationMap G a c u v x) =
    algebraMap A (FullJacobianOpen G a c k F π hπ u v j he cfull) π ^ 2 * dividedRelationMap G a c k F π hπ u v j he cfull y := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  exact (oldRelationMap_coefficient G a c k F π hπ u v j he cfull x).trans
    ((congrArg (dividedRelationMap G a c k F π hπ u v j he cfull) hxy).trans (by
      simp only [map_mul, map_pow, AlgHom.commutes]))

attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- Finite kernel rows transported to same old/new bases and successor map. -/
def AdaptedDividedJacobianNeighborhood : Prop :=
  AdaptedOldBasisNeighborhood G a c k F hk π hker hπ hε ∧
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
        (@LiteralDividedPresentation.DividedJacobianConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf
          (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
          (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit

theorem adaptedDividedJacobianNeighborhood_of_old
    (h : AdaptedOldBasisNeighborhood G a c k F hk π hker hπ hε) :
    AdaptedDividedJacobianNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, haug, hcounit⟩ := h.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  exact ⟨h, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    ⟨(@LiteralDividedPresentation.dividedJacobianConclusion A (Localization.Away v) _ _ _
      _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
      π (selectedFinalEquations G a c k u v j) cfull _ hfull
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) hπ
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      _ _ (fun i => dividedRelationMap_square G a c k F π hπ u v j he cfull _ _
        (dividedKernelGenerators_spec G a c k F π hπirr hkmax hk hr i).1)
      haug, hcounit⟩⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives the finite pi-squared Jacobian rows in matching
old/new identity bases and the same recursive successor comparison. -/
theorem geometricDilatationStage_adaptedDividedJacobian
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
          Center.AdaptedDividedJacobianNeighborhood G a c κ F D.reduction_surjective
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
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hε, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal, D.uniformizer_irreducible.maximalIdeal_eq,
      ← D.reduction_kernel]
    exact hx
  have hπκ : algebraMap A κ D.uniformizer = 0 := by
    change D.uniformizer ∈ RingHom.ker D.reduction
    rw [D.reduction_kernel]
    exact Ideal.mem_span_singleton_self _
  have hAmb := Center.adaptedAmbientNeighborhood_exists G a c κ hε
    D.reduction_surjective D.uniformizer D.reduction_kernel hreflect
  have hPoly := Center.adaptedPolynomialNeighborhood_of_ambient G a c κ hε
    D.reduction_surjective D.uniformizer hAmb
  have hFull := Center.adaptedFullJacobianNeighborhood_of_polynomial G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero hreflect hPoly
  have hAug := Center.adaptedAugmentedFullNeighborhood_of_full G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero hπκ hFull
  have hSucc := Center.adaptedSuccessorNeighborhood_of_augmented G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε hAug
  have hBlock := Center.adaptedBlockNeighborhood_of_successor G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε hSucc
  have hOld := Center.adaptedOldBasisNeighborhood_of_blocks G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε hBlock
  exact ⟨r, a, c, hε, hr, Center.adaptedDividedJacobianNeighborhood_of_old G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
    D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    hr hOld⟩

end LocalDensityMass.BasedLattice
