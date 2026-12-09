import LocalDensityMass.Foundations.CotangentTheory.AdaptedFullJacobian

/-! Points and augmented coordinate bases on the complete adapted chart.
Residue minor columns exclude new divided variables by the pi entries,
not by an assumption on the chosen columns. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AugmentedSubmersiveChart
open AffineEtaleReduction
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]
variable (e : R ≃ₐ[A] S) (ε : R →ₐ[A] A)

/-- The point transported through a proved algebra equivalence. -/
def counit : S →ₐ[A] A := ε.comp e.symm.toAlgHom

theorem counit_equiv (x : R) : counit e ε (e x) = ε x := by
  simp [counit]

theorem counit_comp : (counit e ε).comp e.toAlgHom = ε := by
  ext x
  exact counit_equiv e ε x

/-- Compatible coordinate maps induce inverse augmented cotangent maps. -/
def cotangentEquiv : IdentityDifferential.Module R ε ≃ₗ[A]
    IdentityDifferential.Module S (counit e ε) := by
  let f := IdentityDifferential.map R ε (counit e ε) e.toAlgHom (counit_comp e ε)
  let b := IdentityDifferential.map S (counit e ε) ε e.symm.toAlgHom rfl
  have hf (x : R) : f (IdentityDifferential.d R ε x) =
      IdentityDifferential.d S (counit e ε) (e x) :=
    IdentityDifferential.map_d R ε (counit e ε) e.toAlgHom (counit_comp e ε) x
  have hb (x : S) : b (IdentityDifferential.d S (counit e ε) x) =
      IdentityDifferential.d R ε (e.symm x) :=
    IdentityDifferential.map_d S (counit e ε) ε e.symm.toAlgHom rfl x
  refine LinearEquiv.ofLinear f b ?_ ?_
  · apply IdentityDifferential.linearMap_ext S (counit e ε)
    intro x
    change f (b (IdentityDifferential.d S (counit e ε) x)) =
      IdentityDifferential.d S (counit e ε) x
    exact (congrArg f (hb x)).trans ((hf (e.symm x)).trans
      (congrArg (IdentityDifferential.d S (counit e ε)) (e.apply_symm_apply x)))
  · apply IdentityDifferential.linearMap_ext R ε
    intro x
    change b (f (IdentityDifferential.d R ε x)) = IdentityDifferential.d R ε x
    exact (congrArg b (hf x)).trans ((hb (e x)).trans
      (congrArg (IdentityDifferential.d R ε) (e.symm_apply_apply x)))

theorem cotangentEquiv_d (x : R) :
    cotangentEquiv e ε (IdentityDifferential.d R ε x) =
      IdentityDifferential.d S (counit e ε) (e x) :=
  IdentityDifferential.map_d R ε (counit e ε) e.toAlgHom (counit_comp e ε) x

variable {ι ρ : Type*} [Finite ρ]
variable (P : Algebra.SubmersivePresentation A R ι ρ)

/-- Scalar extension of the genuine submersive differential basis at the point. -/
def basis : Module.Basis ((Set.range P.map)ᶜ : Set ι) A
    (IdentityDifferential.Module R ε) := by
  letI : Algebra R A := ε.toAlgebra
  exact P.basisKaehler.baseChange A

theorem basis_apply (i : ((Set.range P.map)ᶜ : Set ι)) :
    basis ε P i = IdentityDifferential.d R ε (P.val i) := by
  letI : Algebra R A := ε.toAlgebra
  change (P.basisKaehler.baseChange A) i = _
  rw [Module.Basis.baseChange_apply, P.basisKaehler_apply]
  rfl

/-- The same complementary coordinates give a basis after transport. -/
def transportedBasis : Module.Basis ((Set.range P.map)ᶜ : Set ι) A
    (IdentityDifferential.Module S (counit e ε)) :=
  (basis ε P).map (cotangentEquiv e ε)

theorem transportedBasis_apply (i : ((Set.range P.map)ᶜ : Set ι)) :
    transportedBasis e ε P i = IdentityDifferential.d S (counit e ε) (e (P.val i)) := by
  change cotangentEquiv e ε (basis ε P i) = _
  rw [basis_apply, cotangentEquiv_d]

end LocalDensityMass.AugmentedSubmersiveChart
namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable {ι ρ : Type*} [Finite ι] [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι)
variable (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (Q).val (LiteralDividedPresentation.bareMinor Q c))))

/-- The complete minor localization retains the raw identity module. -/
def cotangentEquiv : IdentityDifferential.Module (Open Q c) (counit Q c ε hε) ≃ₗ[A]
    IdentityDifferential.Module R ε := by
  letI : Algebra.FormallyEtale R (Open Q c) :=
    Algebra.FormallyEtale.of_isLocalization
      (Submonoid.powers (MvPolynomial.aeval (Q).val (LiteralDividedPresentation.bareMinor Q c)))
  exact IdentityDifferential.etaleCotangentEquiv R ε (counit Q c ε hε)
    (by ext x; exact counit_coefficient Q c ε hε x)

omit [Finite ι] in
theorem cotangentEquiv_d (x : R) :
    cotangentEquiv Q c ε hε
      (IdentityDifferential.d (Open Q c) (counit Q c ε hε) (algebraMap R (Open Q c) x)) =
        IdentityDifferential.d R ε x := by
  letI : Algebra.FormallyEtale R (Open Q c) :=
    Algebra.FormallyEtale.of_isLocalization
      (Submonoid.powers (MvPolynomial.aeval (Q).val (LiteralDividedPresentation.bareMinor Q c)))
  exact IdentityDifferential.etaleCotangentEquiv_d R ε (counit Q c ε hε) _ x

/-- An explicit augmented basis, retaining every complementary chart coordinate. -/
def augmentedBasis := AugmentedSubmersiveChart.basis (counit Q c ε hε) (presentation Q c)

omit [Finite ι] in
theorem augmentedBasis_apply (i : ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι))) :
    augmentedBasis Q c ε hε i =
      IdentityDifferential.d (Open Q c) (counit Q c ε hε) ((presentation Q c).val i) :=
  AugmentedSubmersiveChart.basis_apply _ _ i

end LocalDensityMass.CompleteJacobianChart
namespace LocalDensityMass.LiteralDividedPresentation
open MvPolynomial
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
variable {k : Type u} [Field k] [Algebra A k]
variable (q : AffineDilatation.Presentation A E π g →ₐ[A] k)

omit [Fintype ι] [Fintype σ] [DecidableEq ρ] in
/-- Every bare new-variable column vanishes in residue characteristic pi=0,
including old equation rows. -/
theorem evaluatedRows_new_zero (hπ : algebraMap A k π = 0) (z : σ) (r : σ ⊕ ρ) :
    evaluatedRows P π g q r (Sum.inl z) = 0 := by
  classical
  let f := q.comp (AffineDilatation.baseMap A E π g)
  have he := evaluatedRows_eq P π g f q rfl
  have hz := congrArg (fun M : Matrix (σ ⊕ ρ) (σ ⊕ ι) k => M r (Sum.inl z)) he
  refine hz.trans ?_
  cases r with
  | inl i =>
    change (if z = i then algebraMap A k π else 0) = 0
    split_ifs <;> simp [hπ]
  | inr i => rfl

omit [Fintype ι] in
/-- A nonzero full residue minor can select only old-variable columns. -/
theorem fullMinor_columns_old (hπ : algebraMap A k π = 0)
    (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
    (hc : q (aeval (presentation P.toPresentation π g).val
      (bareMinor (presentation P.toPresentation π g) c)) ≠ 0) :
    ∀ r, ∃ z : ι, c r = Sum.inr z := by
  intro r
  cases h : c r with
  | inr z => exact ⟨z, rfl⟩
  | inl z =>
    exfalso
    rw [bareMinor_eval] at hc
    exact hc (Matrix.det_eq_zero_of_column_eq_zero r (fun i => by
      change evaluatedRows P π g q i (c r) = 0
      rw [h]
      exact evaluatedRows_new_zero P π g q hπ z i))

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]
variable {ι ρ : Type*} [Finite ι] [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι)
variable (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (Q).val (LiteralDividedPresentation.bareMinor Q c))))
variable (e : Open Q c ≃ₐ[A] S)

/-- The full divided point is transported from the constructed raw point. -/
def transportedCounit := AugmentedSubmersiveChart.counit e (counit Q c ε hε)

omit [Finite ι] in
theorem transportedCounit_coefficient (x : R) :
    transportedCounit Q c ε hε e (e (algebraMap R (Open Q c) x)) = ε x := by
  rw [transportedCounit, AugmentedSubmersiveChart.counit_equiv, counit_coefficient]

/-- Inverse maps on the augmented modules retain coordinates. -/
def transportedCotangentEquiv :=
  AugmentedSubmersiveChart.cotangentEquiv e (counit Q c ε hε)

omit [Finite ι] in
theorem transportedCotangentEquiv_d (x : Open Q c) :
    transportedCotangentEquiv Q c ε hε e (IdentityDifferential.d _ (counit Q c ε hε) x) =
      IdentityDifferential.d S (transportedCounit Q c ε hε e) (e x) :=
  AugmentedSubmersiveChart.cotangentEquiv_d e _ x

/-- An augmented coordinate basis on the transported full divided open. -/
def transportedAugmentedBasis :=
  AugmentedSubmersiveChart.transportedBasis e (counit Q c ε hε) (presentation Q c)

omit [Finite ι] in
theorem transportedAugmentedBasis_apply
    (i : ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι))) :
    transportedAugmentedBasis Q c ε hε e i =
      IdentityDifferential.d S (transportedCounit Q c ε hε e) (e ((presentation Q c).val i)) :=
  AugmentedSubmersiveChart.transportedBasis_apply e _ _ i

/-- A concrete point and literal augmented basis, with no supplied cotangent certificate. -/
def TransportedConclusion : Prop :=
  (∀ x : R, transportedCounit Q c ε hε e (e (algebraMap R (Open Q c) x)) = ε x) ∧
  (∀ x : Open Q c, transportedCotangentEquiv Q c ε hε e
    (IdentityDifferential.d _ (counit Q c ε hε) x) =
      IdentityDifferential.d S (transportedCounit Q c ε hε e) (e x)) ∧
  (∀ i : ((Set.range (presentation Q c).map)ᶜ : Set (Unit ⊕ ι)),
    transportedAugmentedBasis Q c ε hε e i =
      IdentityDifferential.d S (transportedCounit Q c ε hε e) (e ((presentation Q c).val i)))

omit [Finite ι] in
theorem transportedConclusion : TransportedConclusion Q c ε hε e :=
  ⟨transportedCounit_coefficient Q c ε hε e,
    transportedCotangentEquiv_d Q c ε hε e, transportedAugmentedBasis_apply Q c ε hε e⟩

end LocalDensityMass.CompleteJacobianChart
namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ : Type*} {σ : Type} [Finite ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
variable (c : (σ ⊕ ρ) ↪ (σ ⊕ ι)) (hc : ∀ r, ∃ z : ι, c r = Sum.inr z)

/-- Every divided variable is a complementary coordinate of the full
submersive chart, including the new minor-inverse relation. -/
def newCoordinateIndex (i : σ) :
    ((Set.range (CompleteJacobianChart.presentation (presentation P.toPresentation π g) c).map)ᶜ :
      Set (Unit ⊕ (σ ⊕ ι))) := by
  refine ⟨Sum.inr (Sum.inl i), ?_⟩
  rintro ⟨r, hr⟩
  cases r with
  | inl r => cases hr
  | inr r =>
    obtain ⟨z, hz⟩ := hc r
    change Sum.inr (c r) = Sum.inr (Sum.inl i) at hr
    rw [hz] at hr
    cases hr

variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))

omit [Finite ι] in
/-- The new coordinate basis vector is literally the divided generator differential. -/
theorem augmentedBasis_new (i : σ) :
    CompleteJacobianChart.augmentedBasis (presentation P.toPresentation π g) c ε hε
      (newCoordinateIndex P π g c hc i) =
    IdentityDifferential.d _ (CompleteJacobianChart.counit (presentation P.toPresentation π g) c ε hε)
      (algebraMap _ (CompleteJacobianChart.Open (presentation P.toPresentation π g) c)
        (AffineDilatation.generator A E π g i)) := by
  rw [CompleteJacobianChart.augmentedBasis_apply]
  rfl

variable {S : Type u} [CommRing S] [Algebra A S]
variable (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

omit [Finite ι] in
/-- The same new divided coordinates remain basis vectors on the transported full divided identity open. -/
theorem transportedAugmentedBasis_new (i : σ) :
    CompleteJacobianChart.transportedAugmentedBasis (presentation P.toPresentation π g) c ε hε e
      (newCoordinateIndex P π g c hc i) =
    IdentityDifferential.d S
      (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c ε hε e)
      (e (algebraMap _ (CompleteJacobianChart.Open (presentation P.toPresentation π g) c)
        (AffineDilatation.generator A E π g i))) := by
  rw [CompleteJacobianChart.transportedAugmentedBasis_apply]
  rfl

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E S : Type u} [CommRing A] [CommRing E] [CommRing S]
  [Algebra A E] [Algebra A S]
variable {ι ρ : Type*} {σ : Type} [Finite ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
variable (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
variable (εraw : AffineDilatation.Presentation A E π g →ₐ[A] A)
variable (hfull : IsUnit (εraw (MvPolynomial.aeval ((presentation P.toPresentation π g)).val (bareMinor (presentation P.toPresentation π g) c))))
variable (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

omit [Finite ι] in
/-- The transported full point retains ALL old integral coefficients. -/
theorem transportedCounit_old (x : E) :
    (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e) (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.baseMap A E π g x))) = εraw (AffineDilatation.baseMap A E π g x) :=
  CompleteJacobianChart.transportedCounit_coefficient (presentation P.toPresentation π g) c εraw hfull e _

omit [Finite ι] in
/-- The divided generator point is the constructed counit quotient. -/
theorem transportedCounit_new (i : σ) :
    (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e) (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.generator A E π g i))) =
      εraw (AffineDilatation.generator A E π g i) :=
  CompleteJacobianChart.transportedCounit_coefficient (presentation P.toPresentation π g) c εraw hfull e _

omit [Finite ι] in
/-- Literal old/new augmented differentials retain the factor pi. -/
theorem transportedDifferential_division (i : σ) :
    IdentityDifferential.d S (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e)
      (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.baseMap A E π g (g i)))) =
    π • IdentityDifferential.d S (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e)
      (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.generator A E π g i))) := by
  rw [← AffineDilatation.generator_relation A E π g i, map_mul, map_mul]
  have hp : e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (algebraMap A (AffineDilatation.Presentation A E π g) π)) = algebraMap A S π := by
    rw [← IsScalarTower.algebraMap_apply A (AffineDilatation.Presentation A E π g)
      (CompleteJacobianChart.Open (presentation P.toPresentation π g) c), e.commutes]
  rw [hp, IdentityDifferential.d_mul, IdentityDifferential.d_algebraMap, ((CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e)).commutes]
  simp

/-- Transported point/cotangent coordinates together with proved column
exclusion and new-variable basis laws. -/
def AugmentedConclusion : Prop :=
  CompleteJacobianChart.TransportedConclusion (S := S) (presentation P.toPresentation π g) c εraw hfull e ∧
  ∃ hc : ∀ r, ∃ z : ι, c r = Sum.inr z,
    (∀ i : σ, CompleteJacobianChart.transportedAugmentedBasis (S := S) (presentation P.toPresentation π g) c εraw hfull e
        (newCoordinateIndex P π g c hc i) =
      IdentityDifferential.d S (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e)
        (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.generator A E π g i)))) ∧
    (∀ x : E, (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e) (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c)
      (AffineDilatation.baseMap A E π g x))) = εraw (AffineDilatation.baseMap A E π g x)) ∧
    (∀ i : σ, (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e) (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c)
      (AffineDilatation.generator A E π g i))) = εraw (AffineDilatation.generator A E π g i)) ∧
    (∀ i : σ, IdentityDifferential.d S (CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c εraw hfull e)
      (e (algebraMap (AffineDilatation.Presentation A E π g) (CompleteJacobianChart.Open (presentation P.toPresentation π g) c) (AffineDilatation.baseMap A E π g (g i)))) =
        π • CompleteJacobianChart.transportedAugmentedBasis (S := S) (presentation P.toPresentation π g) c εraw hfull e
          (newCoordinateIndex P π g c hc i))

omit [Finite ι] in
/-- Residue vanishing of pi derives the column exclusion, rather than supplying it. -/
theorem augmentedConclusion (k : Type u) [Field k] [Algebra A k]
    (hπ : algebraMap A k π = 0) : AugmentedConclusion P π g c εraw hfull e := by
  let q := (Algebra.ofId A k).comp εraw
  have hn : q (MvPolynomial.aeval ((presentation P.toPresentation π g)).val (bareMinor (presentation P.toPresentation π g) c)) ≠ 0 :=
    (hfull.map (algebraMap A k)).ne_zero
  have hc := fullMinor_columns_old P π g q hπ c hn
  refine ⟨CompleteJacobianChart.transportedConclusion (presentation P.toPresentation π g) c εraw hfull e, hc,
    transportedAugmentedBasis_new P π g c hc εraw hfull e,
    transportedCounit_old P π g c εraw hfull e,
    transportedCounit_new P π g c εraw hfull e, ?_⟩
  intro i
  rw [transportedAugmentedBasis_new]
  exact transportedDifferential_division P π g c εraw hfull e i

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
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
variable [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Canonical target ring structure exposed without nested localization inference. -/
def augmentedFullOpenRing (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :
    CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  unfold FullJacobianOpen
  infer_instance

/-- The target scalar map is the localization algebra. -/
def augmentedFullOpenAlgebra (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))) :
    Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  unfold FullJacobianOpen
  infer_instance

/-- Same full divided identity neighborhood, with point/augmented basis
and derived new-variable exclusion. Prior full ideals and smooth charts retained. -/
def AdaptedAugmentedFullNeighborhood (hk : Function.Surjective (algebraMap A k))
    (π : A) (hπ : π ≠ 0) : Prop :=
  AdaptedFullJacobianNeighborhood G a c k F hε hk π hπ ∧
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
        let efull : CompleteJacobianChart.Open
            (LiteralDividedPresentation.presentation (finalPolynomialPresentation G a c u v).toPresentation
              π (selectedFinalEquations G a c k u v j)) cfull ≃ₐ[A]
            FullJacobianOpen G a c k F π hπ u v j he cfull :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        @LiteralDividedPresentation.AugmentedConclusion A (Localization.Away v)
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
          _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull efull

/-- Every point/basis law and column exclusion is derived from the existing full minor and scalar pi=0. No supplied cotangent or column certificate. -/
theorem adaptedAugmentedFullNeighborhood_of_full
    (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : π ≠ 0)
    (hπk : algebraMap A k π = 0)
    (h : AdaptedFullJacobianNeighborhood G a c k F hε hk π hπ) :
    AdaptedAugmentedFullNeighborhood G a c k F hε hk π hπ := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hraw, hsmooth⟩ := h.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let efull : CompleteJacobianChart.Open
      (LiteralDividedPresentation.presentation (finalPolynomialPresentation G a c u v).toPresentation
        π (selectedFinalEquations G a c k u v j)) cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  exact ⟨h, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    @LiteralDividedPresentation.augmentedConclusion A (Localization.Away v)
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
      _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
      π (selectedFinalEquations G a c k u v j) cfull
      (AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hvunit) hdiv) hfull
      efull k _ _ hπk⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every recursive stage constructs the transported full point,
augmented basis/new-generator laws and old-column exclusion over its residue field. -/
theorem geometricDilatationStage_adaptedAugmentedFull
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
        Center.AdaptedAugmentedFullNeighborhood G a c κ F hε D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero := by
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
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedFullJacobian D m
  have hπκ : algebraMap A κ D.uniformizer = 0 := by
    change D.uniformizer ∈ RingHom.ker D.reduction
    rw [D.reduction_kernel]
    exact Ideal.mem_span_singleton_self _
  exact ⟨r, a, c, hε, Center.adaptedAugmentedFullNeighborhood_of_full G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero hπκ h⟩

end LocalDensityMass.BasedLattice
