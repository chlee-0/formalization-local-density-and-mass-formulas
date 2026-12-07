import LocalDensityMass.Foundations.CotangentTheory.IdentityTorsionBalance

/-! Fraction comparisons of the same augmented identity differential maps.
Universal derivations construct the inverse from the tensor algebra
isomorphism. No differential isomorphism or kernel certificate is assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] (ε : R →ₐ[A] A)

/-- The universal identity derivation evaluated in a counit module. -/
def lift {M : Type u} [AddCommGroup M] [_root_.Module A M]
    (δ : R →ₗ[A] M) (h1 : δ 1 = 0)
    (hmul : ∀ r s, δ (r * s) = ε r • δ s + ε s • δ r) : Module R ε →ₗ[A] M := by
  letI := ε.toAlgebra
  letI : _root_.Module R M := _root_.Module.compHom M ε.toRingHom
  letI : IsScalarTower R A M := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R M := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ' : Derivation A R M :=
    { toLinearMap := δ
      map_one_eq_zero' := h1
      leibniz' := hmul }
  exact (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ'.liftKaehlerDifferential

@[simp] theorem lift_d {M : Type u} [AddCommGroup M] [_root_.Module A M]
    (δ : R →ₗ[A] M) (h1 : δ 1 = 0)
    (hmul : ∀ r s, δ (r * s) = ε r • δ s + ε s • δ r) (r : R) :
    lift R ε δ h1 hmul (d R ε r) = δ r := by
  letI := ε.toAlgebra
  letI : _root_.Module R (Module R ε) := by
    change _root_.Module R (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : IsScalarTower R A (Module R ε) := by
    change IsScalarTower R A (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : _root_.Module R M := _root_.Module.compHom M ε.toRingHom
  letI : IsScalarTower R A M := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R M := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ' : Derivation A R M :=
    { toLinearMap := δ
      map_one_eq_zero' := h1
      leibniz' := hmul }
  change (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ'.liftKaehlerDifferential
    ((TensorProduct.mk R A Ω[R⁄A] 1) (KaehlerDifferential.D A R r)) = _
  exact ((TensorProduct.isBaseChange R Ω[R⁄A] A).lift_eq
    δ'.liftKaehlerDifferential (KaehlerDifferential.D A R r)).trans
      (Derivation.liftKaehlerDifferential_comp_D δ' r)

variable (F : Type u) [CommRing F] [Algebra A F]

/-- The literal scalar extension of the given counit. -/
def tensorCounit : F ⊗[A] R →ₐ[F] F :=
  Algebra.TensorProduct.lift (AlgHom.id F F)
    ((IsScalarTower.toAlgHom A A F).comp ε) (fun _ _ => Commute.all _ _)

@[simp] theorem tensorCounit_tmul (a : F) (r : R) :
    tensorCounit R ε F (a ⊗ₜ[A] r) = a * algebraMap A F (ε r) := rfl

/-- Literal coordinate differentiation extended linearly over F. -/
def tensorD : F ⊗[A] R →ₗ[F] F ⊗[A] Module R ε := (dLinear R ε).baseChange F

@[simp] theorem tensorD_tmul (a : F) (r : R) :
    tensorD R ε F (a ⊗ₜ[A] r) = a ⊗ₜ[A] d R ε r := rfl

/-- Scalar extension preserves the counit Leibniz rule. -/
theorem tensorD_mul (x y : F ⊗[A] R) :
    tensorD R ε F (x * y) =
      tensorCounit R ε F x • tensorD R ε F y +
        tensorCounit R ε F y • tensorD R ε F x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, map_add, hx, hz, add_smul, smul_add]; abel
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz, add_smul, smul_add]; abel
    | tmul b s =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorD_tmul, tensorCounit_tmul,
        d_mul, TensorProduct.tmul_add]
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      · rw [← TensorProduct.smul_tmul]
        simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        congr 1; ring
      · rw [← TensorProduct.smul_tmul]
        simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        congr 1; ring

variable {U : Type u} [CommRing U] [Algebra A U]
variable (εU : U →ₐ[A] A) (f : R →ₐ[A] U) (hf : εU.comp f = ε)
variable (e : F ⊗[A] R ≃ₐ[F] F ⊗[A] U)
variable (he : ∀ a r, e (a ⊗ₜ[A] r) = a ⊗ₜ[A] f r)

include hf he in
/-- The supplied algebra comparison preserves the extended counit. -/
theorem tensorCounit_equiv (x : F ⊗[A] R) :
    tensorCounit U εU F (e x) = tensorCounit R ε F x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [he, tensorCounit_tmul, tensorCounit_tmul]
    have hr : εU (f r) = ε r := DFunLike.congr_fun hf r
    rw [hr]

/-- A derivation on successor coordinates obtained from the generic inverse. -/
def inverseCoordinateD : U →ₗ[A] F ⊗[A] Module R ε :=
  ((tensorD R ε F).restrictScalars A).comp
    (e.symm.toAlgHom.restrictScalars A).toLinearMap |>.comp
      (Algebra.TensorProduct.includeRight : U →ₐ[A] F ⊗[A] U).toLinearMap

@[simp] theorem inverseCoordinateD_one :
    inverseCoordinateD R ε F e 1 = 0 := by
  change tensorD R ε F (e.symm (1 : F ⊗[A] U)) = 0
  rw [map_one, Algebra.TensorProduct.one_def, tensorD_tmul]
  have hd : d R ε 1 = 0 := by
    simpa only [map_one] using d_algebraMap R ε 1
  exact (congrArg (fun z : Module R ε => (1 : F) ⊗ₜ[A] z) hd).trans
    (TensorProduct.tmul_zero (R := A) (Module R ε) (1 : F))

include hf he in
/-- The inverse coordinate derivation uses the successor's same augmentation. -/
theorem inverseCoordinateD_mul (r s : U) :
    inverseCoordinateD R ε F e (r * s) =
      εU r • inverseCoordinateD R ε F e s +
        εU s • inverseCoordinateD R ε F e r := by
  change tensorD R ε F (e.symm ((Algebra.TensorProduct.includeRight :
    U →ₐ[A] F ⊗[A] U) (r * s))) = _
  rw [map_mul, map_mul, tensorD_mul]
  have hc (x : U) : tensorCounit R ε F (e.symm ((1 : F) ⊗ₜ[A] x)) =
      algebraMap A F (εU x) := by
    rw [← tensorCounit_equiv R ε F εU f hf e he, e.apply_symm_apply,
      tensorCounit_tmul, one_mul]
  change tensorCounit R ε F (e.symm ((1 : F) ⊗ₜ[A] r)) •
      tensorD R ε F (e.symm ((1 : F) ⊗ₜ[A] s)) +
      tensorCounit R ε F (e.symm ((1 : F) ⊗ₜ[A] s)) •
      tensorD R ε F (e.symm ((1 : F) ⊗ₜ[A] r)) = _
  rw [hc, hc, algebraMap_smul, algebraMap_smul]
  rfl

/-- The tensor inverse yields an inverse to the fraction differential map. -/
def tensorInverse : F ⊗[A] Module U εU →ₗ[F] F ⊗[A] Module R ε :=
  (lift U εU (inverseCoordinateD R ε F e)
    (inverseCoordinateD_one R ε F e)
    (inverseCoordinateD_mul R ε F εU f hf e he)).liftBaseChange F

@[simp] theorem tensorInverse_d (a : F) (r : U) :
    tensorInverse R ε F εU f hf e he (a ⊗ₜ[A] d U εU r) =
      a • tensorD R ε F (e.symm ((1 : F) ⊗ₜ[A] r)) := by
  simp only [tensorInverse, LinearMap.liftBaseChange_tmul, lift_d]
  rfl

include he in
/-- The differential comparison commutes with the tensor coordinate derivation. -/
theorem tensorMap_tensorD (x : F ⊗[A] R) :
    (map R ε εU f hf).baseChange F (tensorD R ε F x) = tensorD U εU F (e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r => simp only [tensorD_tmul, LinearMap.baseChange_tmul, map_d, he]

/-- The inverse agrees with differentiation after the literal inverse algebra map. -/
theorem tensorInverse_tensorD (x : F ⊗[A] U) :
    tensorInverse R ε F εU f hf e he (tensorD U εU F x) =
      tensorD R ε F (e.symm x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [tensorD_tmul, tensorInverse_d]
    have ht : a ⊗ₜ[A] r = a • ((1 : F) ⊗ₜ[A] r) := by
      rw [TensorProduct.smul_tmul']; simp
    rw [ht, map_smul, map_smul]

/-- Tensor differential maps are determined on the coordinate differentials. -/
theorem tensorLinearMap_ext {M : Type u} [AddCommGroup M] [_root_.Module F M]
    (p q : F ⊗[A] Module R ε →ₗ[F] M)
    (h : ∀ r, p ((1 : F) ⊗ₜ[A] d R ε r) = q ((1 : F) ⊗ₜ[A] d R ε r)) : p = q := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    letI : _root_.Module A M := Module.compHom M (algebraMap A F)
    have hx : x ∈ Submodule.span A (Set.range (d R ε)) := by
      rw [span_range_d]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      have ht : a ⊗ₜ[A] d R ε r = a • ((1 : F) ⊗ₜ[A] d R ε r) := by
        rw [TensorProduct.smul_tmul']; simp
      rw [ht, map_smul, map_smul, h]
    | zero => simp
    | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul b x _ hx =>
      rw [← TensorProduct.smul_tmul, ← algebraMap_smul F b a,
        ← TensorProduct.smul_tmul', map_smul, map_smul, hx]

/-- Algebraic generic formation induces an isomorphism on the same differential map. -/
def tensorEquiv : F ⊗[A] Module R ε ≃ₗ[F] F ⊗[A] Module U εU :=
  LinearEquiv.ofLinear ((map R ε εU f hf).baseChange F)
    (tensorInverse R ε F εU f hf e he) (by
      apply tensorLinearMap_ext U εU F
      intro r
      change (map R ε εU f hf).baseChange F
        (tensorInverse R ε F εU f hf e he (tensorD U εU F ((1 : F) ⊗ₜ[A] r))) = _
      rw [tensorInverse_tensorD, tensorMap_tensorD R ε F εU f hf e he,
        e.apply_symm_apply]
      rfl) (by
      apply tensorLinearMap_ext R ε F
      intro r
      change tensorInverse R ε F εU f hf e he
        ((map R ε εU f hf).baseChange F (tensorD R ε F ((1 : F) ⊗ₜ[A] r))) = _
      rw [tensorMap_tensorD R ε F εU f hf e he, tensorInverse_tensorD,
        e.symm_apply_apply]
      rfl)

variable [IsFractionRing A F]

/-- Fraction tensor zero detects literal torsion, without finite generation. -/
theorem one_tmul_eq_zero_iff_torsion {M : Type u} [AddCommGroup M] [_root_.Module A M]
    (x : M) : ((1 : F) ⊗ₜ[A] x) = 0 ↔ x ∈ Submodule.torsion A M := by
  exact (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A)
    (TensorProduct.mk A F M 1)).trans (Submodule.mem_torsion_iff x).symm

include he in
/-- The generic comparison reflects torsion and supplies torsion preimages. -/
theorem map_mem_torsion_iff (x : Module R ε) :
    map R ε εU f hf x ∈ Submodule.torsion A (Module U εU) ↔
      x ∈ Submodule.torsion A (Module R ε) := by
  rw [← one_tmul_eq_zero_iff_torsion F, ← one_tmul_eq_zero_iff_torsion F]
  change tensorEquiv R ε F εU f hf e he ((1 : F) ⊗ₜ[A] x) = 0 ↔ _
  exact (tensorEquiv R ε F εU f hf e he).map_eq_zero_iff

include he in
/-- In particular every differential kernel element is torsion. -/
theorem ker_le_torsion : LinearMap.ker (map R ε εU f hf) ≤
    Submodule.torsion A (Module R ε) := by
  intro x hx
  apply (map_mem_torsion_iff R ε F εU f hf e he x).mp
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

include he in
/-- The torsion image is exactly the ambient image intersected with torsion. -/
theorem torsion_mem_range_iff (y : Submodule.torsion A (Module U εU)) :
    y ∈ LinearMap.range (LocalDensityMass.TorsionComparison.map (map R ε εU f hf)) ↔
      (y : Module U εU) ∈ LinearMap.range (map R ε εU f hf) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    have ht : x ∈ Submodule.torsion A (Module R ε) :=
      (map_mem_torsion_iff R ε F εU f hf e he x).mp (hx.symm ▸ y.property)
    exact ⟨⟨x, ht⟩, Subtype.ext hx⟩

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineEtaleReduction.Chain
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- The existing finite-chain generic isomorphism with left F scalars. -/
def genericLeftAlgebraEquiv (m : ℕ) :
    F ⊗[A] G.carrier ≃ₐ[F] F ⊗[A] (stage F k K hk π hker hπ G m).carrier :=
  { __ := (Algebra.TensorProduct.comm A F G.carrier).toRingEquiv.trans
        ((genericRingEquiv F k K hk π hker hπ G m).trans
          (Algebra.TensorProduct.comm A _ F).toRingEquiv)
    commutes' := fun a => by
      change ((Algebra.TensorProduct.comm A _ F)
        (genericRingEquiv F k K hk π hker hπ G m
          ((Algebra.TensorProduct.comm A F G.carrier) (a ⊗ₜ[A] (1 : G.carrier))))) =
        a ⊗ₜ[A] 1
      rw [Algebra.TensorProduct.comm_tmul, genericRingEquiv_tmul,
        Algebra.TensorProduct.comm_tmul, map_one] }

@[simp] theorem genericLeftAlgebraEquiv_tmul (m : ℕ) (a : F) (r : G.carrier) :
    genericLeftAlgebraEquiv F k K hk π hker hπ G m (a ⊗ₜ[A] r) =
      a ⊗ₜ[A] coordinateMap F k K hk π hker hπ G m r := by
  change (Algebra.TensorProduct.comm A _ F)
    (genericRingEquiv F k K hk π hker hπ G m
      ((Algebra.TensorProduct.comm A F G.carrier) (a ⊗ₜ[A] r))) = _
  rw [Algebra.TensorProduct.comm_tmul, genericRingEquiv_tmul,
    Algebra.TensorProduct.comm_tmul]

/-- Fraction extension of the literal finite-chain identity differential comparison. -/
def coordinateDifferentialTensorEquiv (m : ℕ) :
    F ⊗[A] identityDifferential (A := A) G.carrier ≃ₗ[F]
      F ⊗[A] stageIdentityDifferential F k K hk π hker hπ G m :=
  IdentityDifferential.tensorEquiv G.carrier (counit (A := A) G.carrier) F
    (counit (A := A) (stage F k K hk π hker hπ G m).carrier)
    (coordinateMap F k K hk π hker hπ G m)
    (coordinateMap_counit F k K hk π hker hπ G m)
    (genericLeftAlgebraEquiv F k K hk π hker hπ G m)
    (genericLeftAlgebraEquiv_tmul F k K hk π hker hπ G m)

/-- This isomorphism is the scalar extension of the same existing differential map. -/
theorem coordinateDifferentialTensorEquiv_apply (m : ℕ)
    (x : F ⊗[A] identityDifferential (A := A) G.carrier) :
    coordinateDifferentialTensorEquiv F k K hk π hker hπ G m x =
      (coordinateDifferentialMap F k K hk π hker hπ G m).baseChange F x := rfl

/-- Every finite comparison reflects identity torsion. -/
theorem coordinateDifferentialMap_mem_torsion_iff (m : ℕ)
    (x : identityDifferential (A := A) G.carrier) :
    coordinateDifferentialMap F k K hk π hker hπ G m x ∈
      Submodule.torsion A (stageIdentityDifferential F k K hk π hker hπ G m) ↔
      x ∈ Submodule.torsion A (identityDifferential (A := A) G.carrier) :=
  IdentityDifferential.map_mem_torsion_iff G.carrier (counit (A := A) G.carrier) F
    (counit (A := A) (stage F k K hk π hker hπ G m).carrier)
    (coordinateMap F k K hk π hker hπ G m)
    (coordinateMap_counit F k K hk π hker hπ G m)
    (genericLeftAlgebraEquiv F k K hk π hker hπ G m)
    (genericLeftAlgebraEquiv_tmul F k K hk π hker hπ G m) x

/-- Every finite differential comparison kernel consists of torsion. -/
theorem coordinateDifferentialMap_ker_le_torsion (m : ℕ) :
    LinearMap.ker (coordinateDifferentialMap F k K hk π hker hπ G m) ≤
      Submodule.torsion A (identityDifferential (A := A) G.carrier) := by
  intro x hx
  apply (coordinateDifferentialMap_mem_torsion_iff F k K hk π hker hπ G m x).mp
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

/-- The existing ambient power range bound has torsion preimages. -/
theorem coordinateTorsionMap_pow_smul_mem_range (m : ℕ)
    (x : Submodule.torsion A (stageIdentityDifferential F k K hk π hker hπ G m)) :
    π ^ m • x ∈ LinearMap.range
      (LocalDensityMass.TorsionComparison.map (coordinateDifferentialMap F k K hk π hker hπ G m)) := by
  obtain ⟨y, hy⟩ := coordinateDifferentialMap_pow_smul_mem_range F k K hk π hker hπ G m x
  have ht : y ∈ Submodule.torsion A (identityDifferential (A := A) G.carrier) := by
    apply (coordinateDifferentialMap_mem_torsion_iff F k K hk π hker hπ G m y).mp
    rw [hy]
    exact Submodule.smul_mem _ _ x.property
  exact ⟨⟨y, ht⟩, Subtype.ext hy⟩

/-- At length one the finite differential is the existing saturated step map. -/
theorem coordinateDifferentialMap_one :
    coordinateDifferentialMap F k K hk π hker hπ G 1 = stepDifferentialMap F k K hk π hker hπ G := rfl

/-- Every saturated successor map reflects identity torsion. -/
theorem stepDifferentialMap_mem_torsion_iff (x : identityDifferential (A := A) G.carrier) :
    stepDifferentialMap F k K hk π hker hπ G x ∈
      Submodule.torsion A (identityDifferential (A := A) (step F k K hk π hker hπ G).carrier) ↔
      x ∈ Submodule.torsion A (identityDifferential (A := A) G.carrier) := by
  rw [← coordinateDifferentialMap_one F k K hk π hker hπ G]
  exact coordinateDifferentialMap_mem_torsion_iff F k K hk π hker hπ G 1 x

/-- The same single-step torsion cokernel used in the balance is killed by π. -/
theorem stepTorsionCokernel_pi_smul
    (x : Submodule.torsion A (identityDifferential (A := A) (step F k K hk π hker hπ G).carrier) ⧸
      LinearMap.range (LocalDensityMass.TorsionComparison.map (stepDifferentialMap F k K hk π hker hπ G))) :
    π • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨z, hz⟩ := coordinateTorsionMap_pow_smul_mem_range F k K hk π hker hπ G 1 y
  refine ⟨z, ?_⟩
  have hm : LocalDensityMass.TorsionComparison.map (stepDifferentialMap F k K hk π hker hπ G) z =
      LocalDensityMass.TorsionComparison.map (coordinateDifferentialMap F k K hk π hker hπ G 1) z :=
    congrArg (fun f : identityDifferential (A := A) G.carrier →ₗ[A]
      identityDifferential (A := A) (step F k K hk π hker hπ G).carrier =>
        LocalDensityMass.TorsionComparison.map f z)
      (coordinateDifferentialMap_one F k K hk π hker hπ G).symm
  exact hm.trans (hz.trans (congrArg (fun a : A => a • y) (pow_one π)))

end LocalDensityMass.AffineEtaleReduction.Chain


namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- The finite comparison induces its fraction differential isomorphism. -/
def geometricDilatationStage_identityDifferentialTensorEquiv (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    F ⊗[A] identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier ≃ₗ[F]
      F ⊗[A] identityDifferential (A := A) (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Chain.coordinateDifferentialTensorEquiv F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m

/-- Its forward map is exactly fraction extension of the prior source differential map. -/
theorem geometricDilatationStage_identityDifferentialTensorEquiv_apply
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (x : F ⊗[A] identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier) :
    L.geometricDilatationStage_identityDifferentialTensorEquiv D m x =
      (L.geometricDilatationStage_identityDifferentialMap D m).baseChange F x := rfl

/-- Comparisons reflect torsion. No torsion preimage is assumed. -/
theorem geometricDilatationStage_identityDifferentialMap_mem_torsion_iff
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (x : identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier) :
    L.geometricDilatationStage_identityDifferentialMap D m x ∈
      Submodule.torsion A (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier) ↔
      x ∈ Submodule.torsion A (identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier) := by
  rw [← IdentityDifferential.one_tmul_eq_zero_iff_torsion F,
    ← IdentityDifferential.one_tmul_eq_zero_iff_torsion F]
  change L.geometricDilatationStage_identityDifferentialTensorEquiv D m ((1 : F) ⊗ₜ[A] x) = 0 ↔ _
  exact (L.geometricDilatationStage_identityDifferentialTensorEquiv D m).map_eq_zero_iff

/-- Every finite differential kernel element belongs to the identity torsion. -/
theorem geometricDilatationStage_identityDifferentialMap_ker_le_torsion
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    LinearMap.ker (L.geometricDilatationStage_identityDifferentialMap D m) ≤
      Submodule.torsion A (identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier) := by
  intro x hx
  apply (L.geometricDilatationStage_identityDifferentialMap_mem_torsion_iff D m x).mp
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

/-- Source power range bounds now lift inside the torsion restriction. -/
theorem geometricDilatationStage_identityTorsionMap_pow_smul_mem_range
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (x : Submodule.torsion A
      (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier)) :
    D.uniformizer ^ m • x ∈ LinearMap.range
      (TorsionComparison.map (L.geometricDilatationStage_identityDifferentialMap D m)) := by
  obtain ⟨y, hy⟩ := L.geometricDilatationStage_identityDifferentialMap_pow_smul_mem_range D m x
  have ht : y ∈ Submodule.torsion A
      (identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier) := by
    apply (L.geometricDilatationStage_identityDifferentialMap_mem_torsion_iff D m y).mp
    rw [hy]
    exact Submodule.smul_mem _ _ x.property
  exact ⟨⟨y, ht⟩, Subtype.ext hy⟩

/-- The same torsion cokernel in the proved balance is killed by the uniformizer power. -/
theorem geometricDilatationStage_identityTorsionCokernel_pow_smul
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (x : Submodule.torsion A
      (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier) ⧸
      LinearMap.range (TorsionComparison.map (L.geometricDilatationStage_identityDifferentialMap D m))) :
    D.uniformizer ^ m • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact L.geometricDilatationStage_identityTorsionMap_pow_smul_mem_range D m y

end LocalDensityMass.BasedLattice
