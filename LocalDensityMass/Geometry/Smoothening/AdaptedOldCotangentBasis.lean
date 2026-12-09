import LocalDensityMass.Geometry.Smoothening.AdaptedCotangentBlocks

/-! The old identity cotangent basis at the same complete adapted minor. -/
noncomputable section
namespace LocalDensityMass.UnitMinorSpanning
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]

/-- Inverting the genuine minor detects all coordinate vectors, including empty families. -/
theorem zero_of_rows (J : Matrix ρ ι A) (c : ρ ↪ ι)
    (hJ : IsUnit (Matrix.det (fun r s => J r (c s)))) (w : ι → M)
    (hn : ∀ j, j ∉ Set.range c → w j = 0)
    (hr : ∀ r, ∑ j, J r j • w j = 0) : ∀ j, w j = 0 := by
  classical
  let B : Matrix ρ ρ A := fun r s => J r (c s)
  have hb (r : ρ) : ∑ s, B r s • w (c s) = 0 := by
    have he : (∑ s, B r s • w (c s)) = ∑ j, J r j • w j := by
      change (∑ s, (fun j => J r j • w j) (c s)) = _
      rw [← Finset.sum_map Finset.univ c (fun j => J r j • w j)]
      apply Finset.sum_subset (by simp)
      intro j _ hj
      have hj' : j ∉ Set.range c := by
        simpa using hj
      simp [hn j hj']
    rw [he, hr]
  have hp (r : ρ) : w (c r) = 0 := by
    calc
      w (c r) = ∑ s, (1 : Matrix ρ ρ A) r s • w (c s) := by simp [Matrix.one_apply]
      _ = ∑ s, (B⁻¹ * B) r s • w (c s) := by rw [Matrix.nonsing_inv_mul B hJ]
      _ = ∑ t, B⁻¹ r t • (∑ s, B t s • w (c s)) := by
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hb]
  intro j
  by_cases hj : j ∈ Set.range c
  · obtain ⟨r, rfl⟩ := hj
    exact hp r
  · exact hn j hj

/-- The row values and the nonpivot coordinates span every old coordinate. -/
theorem mem_span (J : Matrix ρ ι A) (c : ρ ↪ ι)
    (hJ : IsUnit (Matrix.det (fun r s => J r (c s)))) (v : ι → M)
    (H : Submodule A M)
    (hn : ∀ j, j ∉ Set.range c → v j ∈ H)
    (hr : ∀ r, ∑ j, J r j • v j ∈ H) : ∀ j, v j ∈ H := by
  have hz := zero_of_rows J c hJ (fun j => H.mkQ (v j))
    (fun j hj => (Submodule.Quotient.mk_eq_zero _).2 (hn j hj))
    (fun r => by
      simp only [← map_smul]
      rw [← map_sum]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hr r))
  exact fun j => (Submodule.Quotient.mk_eq_zero _).1 (hz j)

/-- A same-card finite spanning family is a basis over any commutative ring. -/
def basisOfSpan {I K : Type*} [Fintype I] [Fintype K]
    (b : Module.Basis K A M) (v : I → M) (hcard : Fintype.card I = Fintype.card K)
    (hspan : Submodule.span A (Set.range v) = ⊤) : Module.Basis I A M := by
  letI := Module.Finite.of_basis b
  let f := Finsupp.linearCombination A v
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hspan
  let e := (Finsupp.basisSingleOne : Module.Basis I A (I →₀ A)).equiv b
    (Fintype.equivOfCardEq hcard)
  let hf := OrzechProperty.injective_of_surjective_of_injective e.toLinearMap f e.injective hs
  exact Module.Basis.ofRepr (LinearEquiv.ofBijective f ⟨hf, hs⟩).symm

theorem basisOfSpan_apply {I K : Type*} [Fintype I] [Fintype K]
    (b : Module.Basis K A M) (v : I → M) (hcard : Fintype.card I = Fintype.card K)
    (hspan : Submodule.span A (Set.range v) = ⊤) (i : I) :
    basisOfSpan b v hcard hspan i = v i := by
  classical
  change Finsupp.linearCombination A v (Finsupp.single i 1) = v i
  simp only [Finsupp.linearCombination_single, one_smul]

end LocalDensityMass.UnitMinorSpanning

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction MvPolynomial
attribute [local instance] Classical.propDecidable
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι)) (hc : ∀ r, ∃ z : ι, c r = Sum.inr z)

/-- The same full minor, now as an embedding of old columns. -/
def oldColumn : (σ ⊕ ρ) ↪ ι where
  toFun r := Classical.choose (hc r)
  inj' := by
    intro r s h
    apply c.injective
    rw [Classical.choose_spec (hc r), Classical.choose_spec (hc s)]
    exact congrArg Sum.inr h

omit [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ] in
theorem oldColumn_spec (r : σ ⊕ ρ) : c r = Sum.inr (oldColumn c hc r) :=
  Classical.choose_spec (hc r)

omit [DecidableEq ρ] in
/-- Scalar cotangents obey the polynomial chain rule at the point. -/
theorem identity_polynomial (ε : E →ₐ[A] A) (p : MvPolynomial ι A) :
    IdentityDifferential.d E ε (aeval P.val p) =
      ∑ z, ε (aeval P.val (pderiv z p)) • IdentityDifferential.d E ε (P.val z) := by
  classical
  apply (AugmentedSubmersiveChart.basis ε P).repr.injective
  ext i
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  let δ := AmbientDifferentialCoordinates.coordinateDerivation P.basisKaehler i
  have hl (x : E) : ((AugmentedSubmersiveChart.basis ε P).repr
      (IdentityDifferential.d E ε x)) i = ε (δ x) := by
    exact (AmbientDifferentialCoordinates.coefficient_counit P.basisKaehler ε x i).symm
  simp only [hl]
  rw [derivative_polynomial P.toPresentation δ p, map_sum]
  simp only [map_mul]

variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))

/-- The old augmentation is the raw point on all integral coordinates. -/
def oldCounit : E →ₐ[A] A := ε.comp (AffineDilatation.baseMap A E π g)

def oldPointRows : Matrix (σ ⊕ ρ) ι A :=
  fun r z => evaluatedRows P π g ε r (Sum.inr z)

omit [Fintype ι] in
include hε in
/-- The raw unit minor is literally the unit old-column minor at this point. -/
theorem oldPointRows_unit :
    IsUnit (Matrix.det (fun r s => oldPointRows P π g ε r (oldColumn c hc s))) := by
  let M : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A :=
    Matrix.of (fun r s => oldPointRows P π g ε r (oldColumn c hc s))
  let N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A := Matrix.of (fun r s =>
    ε (aeval (presentation P.toPresentation π g).val
      (pderiv (c s) ((presentation P.toPresentation π g).relation r))))
  have hmat : M = N := by
    ext r s
    exact congrArg (evaluatedRows P π g ε r) (oldColumn_spec c hc s).symm
  have hn : IsUnit N.det := (bareMinor_eval (presentation P.toPresentation π g) c ε) ▸ hε
  exact (congrArg Matrix.det hmat).symm ▸ hn

omit [Fintype σ] [DecidableEq ρ] in
/-- New rows are minus the selected differentials; old rows vanish identically. -/
theorem oldPointRows_d (r : σ ⊕ ρ) :
    (∑ z, oldPointRows P π g ε r z • IdentityDifferential.d E (oldCounit π g ε) (P.val z)) =
      Sum.elim (fun i => -IdentityDifferential.d E (oldCounit π g ε) (g i))
        (fun _ => 0) r := by
  have he := evaluatedRows_eq P π g (oldCounit π g ε) ε rfl
  cases r with
  | inl i =>
    have hrow (z : ι) : oldPointRows P π g ε (Sum.inl i) z =
        -oldCounit π g ε (aeval P.val (pderiv z (P.σ (g i)))) :=
      congrArg (fun J : Matrix (σ ⊕ ρ) (σ ⊕ ι) A => J (Sum.inl i) (Sum.inr z)) he
    change (∑ z, oldPointRows P π g ε (Sum.inl i) z •
      IdentityDifferential.d E (oldCounit π g ε) (P.val z)) =
      -IdentityDifferential.d E (oldCounit π g ε) (g i)
    simp only [hrow, neg_smul]
    rw [Finset.sum_neg_distrib]
    rw [← identity_polynomial P (oldCounit π g ε), P.aeval_val_σ]
  | inr r =>
    have hrow (z : ι) : oldPointRows P π g ε (Sum.inr r) z =
        oldCounit π g ε (aeval P.val (pderiv z (P.relation r))) :=
      congrArg (fun J : Matrix (σ ⊕ ρ) (σ ⊕ ι) A => J (Sum.inr r) (Sum.inr z)) he
    change (∑ z, oldPointRows P π g ε (Sum.inr r) z •
      IdentityDifferential.d E (oldCounit π g ε) (P.val z)) = 0
    simp only [hrow]
    rw [← identity_polynomial P (oldCounit π g ε), P.aeval_val_relation]
    exact (IdentityDifferential.dLinear E (oldCounit π g ε)).map_zero

/-- The candidate old basis keeps selected integral equations and the nonpivot old variables. -/
def oldFamily : (σ ⊕ OldCoordinate c) → IdentityDifferential.Module E (oldCounit π g ε) :=
  Sum.elim (fun i => IdentityDifferential.d E (oldCounit π g ε) (g i))
    (fun z => IdentityDifferential.d E (oldCounit π g ε) (P.val z.val))

include hc hε in
/-- No old differential is lost: invert the same full minor. -/
theorem oldFamily_spans : Submodule.span A (Set.range (oldFamily P π g c ε)) = ⊤ := by
  classical
  let H := Submodule.span A (Set.range (oldFamily P π g c ε))
  have hd : ∀ z, IdentityDifferential.d E (oldCounit π g ε) (P.val z) ∈ H := by
    apply UnitMinorSpanning.mem_span (oldPointRows P π g ε) (oldColumn c hc)
      (oldPointRows_unit P π g c hc ε hε)
    · intro z hz
      apply Submodule.subset_span
      refine ⟨Sum.inr ⟨z, ?_⟩, rfl⟩
      rintro ⟨r, hr⟩
      apply hz
      exact ⟨r, Sum.inr.inj ((oldColumn_spec c hc r).symm.trans hr)⟩
    · intro r
      rw [oldPointRows_d]
      cases r with
      | inl i => exact H.neg_mem (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      | inr r => exact H.zero_mem
  apply top_unique
  rw [← (AugmentedSubmersiveChart.basis (oldCounit π g ε) P).span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨z, rfl⟩
  rw [AugmentedSubmersiveChart.basis_apply]
  exact hd z.val

omit [DecidableEq ρ] in
include hc in
/-- The complete minor selects exactly as many old columns as there are old and new rows. -/
theorem oldFamily_card : Fintype.card (σ ⊕ OldCoordinate c) =
    Fintype.card ((Set.range P.map)ᶜ : Set ι) := by
  classical
  have hp (z : ι) : Sum.inr z ∈ Set.range c ↔ z ∈ Set.range (oldColumn c hc) := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, Sum.inr.inj ((oldColumn_spec c hc r).symm.trans hr)⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, oldColumn_spec c hc r⟩
  have he := Fintype.card_congr (Equiv.subtypeEquivRight (fun z => not_congr (hp z)))
  have hle := Fintype.card_le_of_injective (oldColumn c hc) (oldColumn c hc).injective
  have hP := Fintype.card_le_of_injective P.map P.map_inj
  simp only [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
  have hco : Fintype.card (OldCoordinate c) = Fintype.card ι -
      (Fintype.card σ + Fintype.card ρ) := by
    change Fintype.card {z : ι // Sum.inr z ∉ Set.range c} = _
    rw [he]
    change Fintype.card ((Set.range (oldColumn c hc))ᶜ : Set ι) = _
    rw [Fintype.card_compl_set, Set.card_range_of_injective (oldColumn c hc).injective,
      Fintype.card_sum]
  simp only [Fintype.card_sum] at hle ⊢
  rw [hco]
  omega

include hc hε in
/-- The selected equations and remaining old variables form an OLD augmented basis. -/
def oldBasis : Module.Basis (σ ⊕ OldCoordinate c) A
    (IdentityDifferential.Module E (oldCounit π g ε)) :=
  UnitMinorSpanning.basisOfSpan (AugmentedSubmersiveChart.basis (oldCounit π g ε) P)
    (oldFamily P π g c ε) (oldFamily_card P c hc) (oldFamily_spans P π g c hc ε hε)

include hc hε in
theorem oldBasis_apply (z : σ ⊕ OldCoordinate c) :
    oldBasis P π g c hc ε hε z = oldFamily P π g c ε z :=
  UnitMinorSpanning.basisOfSpan_apply _ _ _ _ z

include hc hε in
theorem oldBasis_repr_selected (i : σ) :
    (oldBasis P π g c hc ε hε).repr (IdentityDifferential.d E (oldCounit π g ε) (g i)) =
      Finsupp.single (Sum.inl i) 1 := by
  change (oldBasis P π g c hc ε hε).repr (oldFamily P π g c ε (Sum.inl i)) = _
  rw [← oldBasis_apply P π g c hc ε hε (Sum.inl i)]
  exact Module.Basis.repr_self _ _

include hc hε in
theorem oldBasis_repr_old (z : OldCoordinate c) :
    (oldBasis P π g c hc ε hε).repr (IdentityDifferential.d E (oldCounit π g ε) (P.val z.val)) =
      Finsupp.single (Sum.inr z) 1 := by
  change (oldBasis P π g c hc ε hε).repr (oldFamily P π g c ε (Sum.inr z)) = _
  rw [← oldBasis_apply P π g c hc ε hε (Sum.inr z)]
  exact Module.Basis.repr_self _ _

variable {S : Type u} [CommRing S] [Algebra A S]
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

/-- The literal old-to-full-divided coefficient map. -/
def oldComparison : E →ₐ[A] S :=
  e.toAlgHom.comp ((IsScalarTower.toAlgHom A _ _).comp (AffineDilatation.baseMap A E π g))

omit [Fintype ι] in
theorem oldComparison_counit :
    (CompleteJacobianChart.transportedCounit _ c ε hε e).comp (oldComparison P π g c e) =
      oldCounit π g ε := by
  ext x
  exact CompleteJacobianChart.transportedCounit_coefficient _ c ε hε e _

/-- The augmented coefficient differential, with compatible points. -/
def oldDifferential : IdentityDifferential.Module E (oldCounit π g ε) →ₗ[A]
    IdentityDifferential.Module S (CompleteJacobianChart.transportedCounit _ c ε hε e) :=
  IdentityDifferential.map E (oldCounit π g ε) _ (oldComparison P π g c e)
    (oldComparison_counit P π g c ε hε e)

include hc in
/-- Selected old basis vectors map to pi times the new divided basis vectors. -/
theorem oldDifferential_selected (i : σ) :
    oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε (Sum.inl i)) =
      π • blockBasis P π g c hc ε hε e (Sum.inl i) := by
  rw [oldBasis_apply]
  change IdentityDifferential.map E (oldCounit π g ε) _ _ _
    (IdentityDifferential.d E (oldCounit π g ε) (g i)) = _
  rw [IdentityDifferential.map_d]
  exact blockBasis_division P π g c hc ε hε e i

include hc in
/-- Remaining old basis vectors map to the identity block of the same new basis. -/
theorem oldDifferential_old (z : OldCoordinate c) :
    oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε (Sum.inr z)) =
      blockBasis P π g c hc ε hε e (Sum.inr z) := by
  rw [oldBasis_apply]
  change IdentityDifferential.map E (oldCounit π g ε) _ _ _
    (IdentityDifferential.d E (oldCounit π g ε) (P.val z.val)) = _
  rw [IdentityDifferential.map_d]
  exact (blockBasis_old P π g c hc ε hε e z).symm

include hc in
/-- Coefficient coordinates are single pi or single one in the matching new basis. -/
theorem oldDifferential_repr (z : σ ⊕ OldCoordinate c) :
    (blockBasis P π g c hc ε hε e).repr
      (oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε z)) =
      Sum.elim (fun i => Finsupp.single (Sum.inl i) π)
        (fun z => Finsupp.single (Sum.inr z) 1) z := by
  classical
  cases z with
  | inl i =>
    rw [oldDifferential_selected P π g c hc ε hε e i, map_smul, Module.Basis.repr_self]
    simp
  | inr z =>
    rw [oldDifferential_old P π g c hc ε hε e z, Module.Basis.repr_self]
    rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The constructed raw point restricts to the same integral counit. -/
theorem oldCounit_raw (η : E →ₐ[A] A) (hdiv : ∀ i, ∃ z : A, η (g i) = π * z) :
    oldCounit π g (AdaptedMinorLocalization.rawCounit A E π g η hdiv) = η := by
  ext x
  exact AdaptedMinorLocalization.rawCounit_coefficient A E π g η hdiv x

variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (εT : T →ₐ[A] A)
  (hf : εT.comp f = ε)

/-- Old and new bases have pi/identity coefficient blocks at the same minor. -/
def OldBasisConclusion : Prop :=
  BlockConclusion P π g c ε hε e f εT hf ∧
  ∃ hc : ∀ r, ∃ z : ι, c r = Sum.inr z,
    (∀ z, oldBasis P π g c hc ε hε z = oldFamily P π g c ε z) ∧
    (∀ i, (oldBasis P π g c hc ε hε).repr
      (IdentityDifferential.d E (oldCounit π g ε) (g i)) = Finsupp.single (Sum.inl i) 1) ∧
    (∀ z : OldCoordinate c, (oldBasis P π g c hc ε hε).repr
      (IdentityDifferential.d E (oldCounit π g ε) (P.val z.val)) = Finsupp.single (Sum.inr z) 1) ∧
    (∀ i, oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε (Sum.inl i)) =
      π • blockBasis P π g c hc ε hε e (Sum.inl i)) ∧
    (∀ z, oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε (Sum.inr z)) =
      blockBasis P π g c hc ε hε e (Sum.inr z)) ∧
    (∀ z, (blockBasis P π g c hc ε hε e).repr
      (oldDifferential P π g c ε hε e (oldBasis P π g c hc ε hε z)) =
      Sum.elim (fun i => Finsupp.single (Sum.inl i) π)
        (fun z => Finsupp.single (Sum.inr z) 1) z)

theorem oldBasisConclusion (h : BlockConclusion P π g c ε hε e f εT hf) :
    OldBasisConclusion P π g c ε hε e f εT hf := by
  obtain ⟨hc, _⟩ := h.2
  exact ⟨h, hc, oldBasis_apply P π g c hc ε hε, oldBasis_repr_selected P π g c hc ε hε,
    oldBasis_repr_old P π g c hc ε hε, oldDifferential_selected P π g c hc ε hε e,
    oldDifferential_old P π g c hc ε hε e, oldDifferential_repr P π g c hc ε hε e⟩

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
def AdaptedOldBasisNeighborhood : Prop :=
  AdaptedBlockNeighborhood G a c k F hk π hker hπ hε ∧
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
        (@LiteralDividedPresentation.OldBasisConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit

theorem adaptedOldBasisNeighborhood_of_blocks
    (h : AdaptedBlockNeighborhood G a c k F hk π hker hπ hε) :
    AdaptedOldBasisNeighborhood G a c k F hk π hker hπ hε := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, haug⟩ := h.2
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  exact ⟨h, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    ⟨(@LiteralDividedPresentation.oldBasisConclusion A (Localization.Away v) _ _ _
      _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
      π (selectedFinalEquations G a c k u v j) cfull _ hfull
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull)
      (successorRawMap G a c k F π hπ u v j he)
      (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
      (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
      haug, LiteralDividedPresentation.oldCounit_raw π (selectedFinalEquations G a c k u v j)
        (adaptedCounit G a c hε u hu v hvunit) hdiv⟩⟩

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every recursive stage derives adapted OLD cotangent bases and pi/identity comparison blocks
on same full divided neighborhoods and their recursive successor maps. -/
theorem geometricDilatationStage_adaptedOldBasis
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
        Center.AdaptedOldBasisNeighborhood G a c κ F D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε := by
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
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedBlocks D m
  exact ⟨r, a, c, hε, Center.adaptedOldBasisNeighborhood_of_blocks G a c κ F
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε h⟩

end LocalDensityMass.BasedLattice
