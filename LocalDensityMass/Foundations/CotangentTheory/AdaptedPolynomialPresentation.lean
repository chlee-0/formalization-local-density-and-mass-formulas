import LocalDensityMass.Foundations.CotangentTheory.AdaptedAmbientJacobian

/-! Literal polynomial presentations of the adapted raw dilatation. The old
ambient relations and localization variables are retained. Saturation and
smoothness of the divided ambient are separate from this presentation. -/
noncomputable section
namespace LocalDensityMass.LiteralDividedPresentation
open MvPolynomial
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ σ : Type*} (P : Algebra.Presentation A E ι ρ) (π : A) (g : σ → E)

/-- The polynomial lift of each selected integral equation. -/
def equation (i : σ) : MvPolynomial (σ ⊕ ι) A :=
  C π * X (Sum.inl i) - rename Sum.inr (P.σ (g i))

/-- Coefficient evaluation keeps the new divided variables literal. -/
def coefficientMap : MvPolynomial (σ ⊕ ι) A →ₐ[A] MvPolynomial σ E :=
  aeval (Sum.elim X (C ∘ P.val))

theorem coefficientMap_equation (i : σ) :
    coefficientMap P (equation P π g i) = AffineDilatation.equation A E π g i := by
  simp [coefficientMap, equation, aeval_rename, AffineDilatation.equation]

theorem coefficientMap_surjective : Function.Surjective (coefficientMap (σ := σ) P) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨rename Sum.inr (P.σ a), by simp [coefficientMap, aeval_rename]⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    exact ⟨x * X (Sum.inl i), by simp [coefficientMap]⟩

theorem coefficientMap_kernel :
    RingHom.ker (coefficientMap (σ := σ) P) = P.ker.map (rename Sum.inr) := by
  have h : coefficientMap (σ := σ) P =
      (mapAlgHom (aeval P.val)).comp (sumAlgEquiv A σ ι).toAlgHom := by
    ext i : 1
    cases i <;> simp [coefficientMap]
  rw [h]
  change Ideal.comap (sumAlgEquiv A σ ι).toRingHom (RingHom.ker (mapAlgHom (aeval P.val))) = _
  rw [MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom A (MvPolynomial ι A) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ]
  change Ideal.comap (sumAlgEquiv A σ ι) (Ideal.map (sumAlgEquiv A σ ι) _) = _
  rw [Ideal.comap_map_of_bijective _ (sumAlgEquiv A σ ι).bijective, P.ker_eq_ker_aeval_val]

/-- Literal lifted equations and old relations compute the full pullback ideal. -/
theorem relation_span :
    Ideal.span (Set.range (Sum.elim (equation P π g)
      (fun r => rename Sum.inr (P.relation r)))) =
    (AffineDilatation.ideal A E π g).comap (coefficientMap P) := by
  have he : coefficientMap P '' Set.range (equation P π g) =
      Set.range (AffineDilatation.equation A E π g) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (coefficientMap_equation P π g i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, coefficientMap_equation P π g i⟩
  rw [AffineDilatation.ideal, ← he, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ (coefficientMap_surjective P)]
  rw [Set.Sum.elim_range, Ideal.span_union, coefficientMap_kernel,
    ← P.span_range_relation_eq_ker, Ideal.map_span]
  rw [← Set.range_comp]
  rfl

/-- The entire polynomial kernel consists of the old relations and literal
piY-g lifts. No assertion that the raw quotient is torsion-free is used. -/
def presentation : Algebra.Presentation A (AffineDilatation.Presentation A E π g)
    (σ ⊕ ι) (σ ⊕ ρ) := by
  letI : IsScalarTower A E (AffineDilatation.Presentation A E π g) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := E)
      (A := AffineDilatation.Presentation A E π g) (fun _ => rfl)
  let Q : Algebra.Presentation E (AffineDilatation.Presentation A E π g) σ σ :=
    Algebra.Presentation.naive (v := AffineDilatation.equation A E π g)
  refine { toGenerators := Q.toGenerators.comp P.toGenerators
           relation := Sum.elim (equation P π g) (fun r => rename Sum.inr (P.relation r))
           span_range_relation_eq_ker := ?_ }
  have hc : MvPolynomial.aeval (Q.toGenerators.comp P.toGenerators).val =
      (MvPolynomial.aevalTower (IsScalarTower.toAlgHom A E _) Q.val).comp (coefficientMap P) := by
    ext i
    cases i <;> simp [Algebra.Generators.comp_val, coefficientMap]
  rw [Algebra.Generators.ker_eq_ker_aeval_val, hc, ← AlgHom.comap_ker]
  change _ = Ideal.comap _ (RingHom.ker (MvPolynomial.aeval Q.val))
  rw [← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker]
  exact relation_span P π g

theorem presentation_relation_inl (i : σ) :
    (presentation P π g).relation (Sum.inl i) = equation P π g i := rfl

theorem presentation_relation_inr (r : ρ) :
    (presentation P π g).relation (Sum.inr r) = rename Sum.inr (P.relation r) := rfl

/-- New-variable entries of the polynomial Jacobian are pi times the
identity matrix, including the empty-family case. -/
theorem equation_pderiv_inl [DecidableEq σ] (i j : σ) :
    pderiv (Sum.inl j) (equation P π g i) = if j = i then C π else 0 := by
  classical
  have hz : pderiv (Sum.inl j) (rename Sum.inr (P.σ (g i))) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    cases hz
  simp [equation, hz, Pi.single_apply, eq_comm]

/-- Old-variable entries retain the partial derivatives of the chosen polynomial lifts, rather than assuming the ambient is polynomial. -/
theorem equation_pderiv_inr (i : σ) (j : ι) :
    pderiv (Sum.inr j) (equation P π g i) =
      -rename Sum.inr (pderiv j (P.σ (g i))) := by
  classical
  simp [equation, pderiv_rename Sum.inr_injective]

/-- Evaluating an old-variable entry of the literal piY-g Jacobian gives
minus the constant polynomial of the old lift's partial derivative. -/
theorem equation_pderiv_inr_coeff (i : σ) (j : ι) :
    coefficientMap P (pderiv (Sum.inr j) (equation P π g i)) =
      -C (aeval P.val (pderiv j (P.σ (g i)))) := by
  rw [equation_pderiv_inr]
  simp [coefficientMap, aeval_rename]

/-- The polynomial chain rule for any ambient derivation. -/
theorem derivative_polynomial [Fintype ι] (δ : Derivation A E E) (p : MvPolynomial ι A) :
    δ (aeval P.val p) = ∑ j, aeval P.val (pderiv j p) * δ (P.val j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp,
      map_add, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib]
    simp only [apply_ite, map_one, map_zero, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Chosen polynomial lifts retain the same chain rule. -/
theorem derivative_lift [Fintype ι] (δ : Derivation A E E) (x : E) :
    δ x = ∑ j, MvPolynomial.aeval P.val (pderiv j (P.σ x)) * δ (P.val j) := by
  simpa only [P.aeval_val_σ] using derivative_polynomial P δ (P.σ x)

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.IdentityJacobianChart
open IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
@[reducible] def polynomialQuotientRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def polynomialAmbientRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def polynomialCoordinateRing (u : Ambient G a c) : CommRing (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def polynomialCoordinateAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def polynomialCoordinateBase (u : Ambient G a c) :
    Algebra A (Center.CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra

/-- The real final smooth ambient presentation retains both additional
localization variables and all old defining relations. -/
def finalPolynomialPresentation (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u) :
    Algebra.SubmersivePresentation A (Localization.Away v)
      (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))) (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s))) :=
  (Algebra.SubmersivePresentation.localizationAway (Localization.Away v) v).comp
    ((Algebra.SubmersivePresentation.localizationAway (Center.CoordinateAmbient G a c u) u).comp
      (ambientPresentation G a c))

/-- The raw selected-generator dilatation has a finite polynomial
presentation over A. This is the raw quotient before scalar saturation. -/
def rawPolynomialPresentation (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (π : A) {d : ℕ} (g : Fin d → Localization.Away v) :
    Algebra.Presentation A (AffineDilatation.Presentation A (Localization.Away v) π g)
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N))))
      (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) :=
  LiteralDividedPresentation.presentation (finalPolynomialPresentation G a c u v).toPresentation π g

/-- Finiteness follows from the displayed variables and relations. -/
theorem raw_finitePresentation (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (π : A) {d : ℕ} (g : Fin d → Localization.Away v) :
    Algebra.FinitePresentation A (AffineDilatation.Presentation A (Localization.Away v) π g) :=
  (rawPolynomialPresentation G a c u v π g).finitePresentation_of_isFinite

/-- Lifted polynomial derivatives, evaluated against coordinate
velocities, give exactly the real final ambient derivative of each equation. -/
def polynomialCoordinateRow (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (x : Localization.Away v)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) : Localization.Away v :=
  let P := (finalPolynomialPresentation G a c u v).toPresentation
  ∑ z, MvPolynomial.aeval P.val (MvPolynomial.pderiv z (P.σ x)) *
    finalCoordinateDerivation G a c u v i (P.val z)

theorem polynomialCoordinateRow_eq (u : Ambient G a c) (v : Center.CoordinateAmbient G a c u)
    (x : Localization.Away v)
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    polynomialCoordinateRow G a c u v x i = finalCoordinateDerivation G a c u v i x :=
  (LiteralDividedPresentation.derivative_lift (finalPolynomialPresentation G a c u v).toPresentation
    (finalCoordinateDerivation G a c u v i) x).symm

end LocalDensityMass.IdentityJacobianChart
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
@[reducible] def polynomialCenterClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def polynomialCenterClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def polynomialCenterClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def polynomialCenterClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance polynomialCenterClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def polynomialCenterQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def polynomialCenterAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def polynomialCenterCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def polynomialCenterCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def polynomialCenterCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def polynomialCenterCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def polynomialCenterCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def polynomialCenterCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def polynomialCenterCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
/-- The same selected equations on the final integral open. -/
def selectedFinalEquations (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k)) : Fin d → Localization.Away v :=
  fun i => algebraMap _ (Localization.Away v)
    (algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k (j i)))

/-- A polynomial Jacobian row evaluated along the ambient
coordinate derivations. The old defining relations are retained. -/
def selectedPolynomialMatrix (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    Matrix (Fin d) (Fin d) (Localization.Away v) :=
  fun i z => polynomialCoordinateRow G a c u v (selectedFinalEquations G a c k u v j i) (t z)

theorem selectedPolynomialMatrix_det (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    (selectedPolynomialMatrix G a c k u v j t).det = finalJacobianMinor G a c k u v j t := by
  unfold selectedPolynomialMatrix finalJacobianMinor
  congr 1
  ext i z
  exact polynomialCoordinateRow_eq G a c u v _ (t z)

variable [Fintype k] [Algebra.FiniteType A B]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Same adapted neighborhood, together with complete raw
polynomial presentations and the polynomial-coordinate determinant law for
its selected family. The identities hold for every further u/v and selection,
so in particular for the witnesses of the retained neighborhood. -/
def AdaptedPolynomialNeighborhood (hk : Function.Surjective (algebraMap A k)) (π : A) : Prop :=
  AdaptedAmbientNeighborhood G a c k hε hk π ∧
  ∀ (u : Ambient G a c) (v : CoordinateAmbient G a c u) (d : ℕ)
    (j : Fin d ↪ Fin (centerGeneratorCount G a c k)),
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    Algebra.FinitePresentation A (AffineDilatation.Presentation A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j)) ∧
    Ideal.span (Set.range P.relation) = P.ker ∧
    ∀ t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
      (selectedPolynomialMatrix G a c k u v j t).det = finalJacobianMinor G a c k u v j t

omit [Algebra.FiniteType A B] in
/-- All new maps, full relations and derivative laws are constructed; no
presentation or new smoothness certificate is supplied. -/
theorem adaptedPolynomialNeighborhood_of_ambient
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (h : AdaptedAmbientNeighborhood G a c k hε hk π) :
    AdaptedPolynomialNeighborhood G a c k hε hk π := by
  refine ⟨h, ?_⟩
  intro u v d j
  exact ⟨raw_finitePresentation G a c u v π (selectedFinalEquations G a c k u v j),
    (rawPolynomialPresentation G a c u v π
    (selectedFinalEquations G a c k u v j)).span_range_relation_eq_ker,
    selectedPolynomialMatrix_det G a c k u v j⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the final adapted ideals and selected conormal basis together
with finite piY-g polynomial presentations, complete raw kernels and
polynomial-coordinate determinant laws on the same final integral open. -/
theorem geometricDilatationStage_adaptedPolynomialPresentation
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
        Center.AdaptedPolynomialNeighborhood G a c κ hε D.reduction_surjective D.uniformizer := by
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
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedAmbientJacobian D m
  exact ⟨r, a, c, hε, Center.adaptedPolynomialNeighborhood_of_ambient G a c κ hε
    D.reduction_surjective D.uniformizer h⟩

end LocalDensityMass.BasedLattice
