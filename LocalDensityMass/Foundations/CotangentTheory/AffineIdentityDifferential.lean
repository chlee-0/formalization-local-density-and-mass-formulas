import LocalDensityMass.Geometry.Smoothening.AffineDilatationGenericFiber

/-! Relative differentials pulled back along the identity counit.
The module and its finite generation use scalar maps. No defect,
decrease, smoothness or termination witness is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]

namespace IdentityDifferential
variable (R : Type u) [CommRing R] [Algebra A R]
variable (ε : R →ₐ[A] A)

/-- The literal pullback of relative Kähler differentials along an augmentation. -/
def Module : Type u :=
  letI := ε.toAlgebra
  A ⊗[R] Ω[R⁄A]

instance moduleAddCommGroup : AddCommGroup (Module R ε) := by
  unfold Module
  infer_instance

instance moduleModule : _root_.Module A (Module R ε) := by
  unfold Module
  infer_instance

/-- Finite type supplies finite generation of the identity module. -/
instance moduleFinite [Algebra.FiniteType A R] : _root_.Module.Finite A (Module R ε) := by
  unfold Module
  infer_instance

/-- The identity differential of a coordinate, with the augmentation scalar action. -/
def d (r : R) : Module R ε :=
  letI := ε.toAlgebra
  (1 : A) ⊗ₜ[R] KaehlerDifferential.D A R r

@[simp] theorem d_add (r s : R) : d R ε (r + s) = d R ε r + d R ε s := by
  letI := ε.toAlgebra
  simp [d, TensorProduct.tmul_add] <;> rfl

@[simp] theorem d_algebraMap (a : A) : d R ε (algebraMap A R a) = 0 := by
  letI := ε.toAlgebra
  simp [d] <;> rfl

@[simp] theorem d_smul (a : A) (r : R) : d R ε (a • r) = a • d R ε r := by
  letI := ε.toAlgebra
  change (1 : A) ⊗ₜ[R] KaehlerDifferential.D A R (a • r) = _
  rw [Derivation.map_smul, ← IsScalarTower.algebraMap_smul R a]
  rw [← TensorProduct.smul_tmul]
  change ε (algebraMap A R a) • (1 : A) ⊗ₜ[R] _ = _
  rw [ε.commutes]
  rfl

/-- The Leibniz rule uses the literal counit coefficients, rather than R coefficients. -/
theorem d_mul (r s : R) :
    d R ε (r * s) = ε r • d R ε s + ε s • d R ε r := by
  letI := ε.toAlgebra
  change (1 : A) ⊗ₜ[R] KaehlerDifferential.D A R (r * s) = _
  rw [Derivation.leibniz, TensorProduct.tmul_add]
  congr 1 <;> rw [← TensorProduct.smul_tmul] <;> rfl

/-- Coordinate differentials form an A-linear map. -/
def dLinear : R →ₗ[A] Module R ε where
  toFun := d R ε
  map_add' := d_add R ε
  map_smul' := d_smul R ε

variable {U : Type u} [CommRing U] [Algebra A U]

/-- An augmentation-preserving coordinate map induces the differential map. -/
def map (εU : U →ₐ[A] A) (f : R →ₐ[A] U) (hf : εU.comp f = ε) :
    Module R ε →ₗ[A] Module U εU := by
  letI := ε.toAlgebra
  letI : _root_.Module R (Module U εU) := _root_.Module.compHom (Module U εU) ε.toRingHom
  letI : IsScalarTower R A (Module U εU) := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R (Module U εU) := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ : Derivation A R (Module U εU) :=
    { toLinearMap := (dLinear U εU).comp f.toLinearMap
      map_one_eq_zero' := by simp [dLinear, d] <;> rfl
      leibniz' := fun r s => by
        change d U εU (f (r * s)) = ε r • d U εU (f s) + ε s • d U εU (f r)
        rw [map_mul, d_mul]
        have he (x : R) : εU (f x) = ε x := DFunLike.congr_fun hf x
        rw [he, he] }
  exact (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ.liftKaehlerDifferential

/-- The induced map sends each coordinate differential to its literal image. -/
@[simp] theorem map_d (εU : U →ₐ[A] A) (f : R →ₐ[A] U) (hf : εU.comp f = ε) (r : R) :
    map R ε εU f hf (d R ε r) = d U εU (f r) := by
  letI := ε.toAlgebra
  letI : _root_.Module R (Module R ε) := by
    change _root_.Module R (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : IsScalarTower R A (Module R ε) := by
    change IsScalarTower R A (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : _root_.Module R (Module U εU) := _root_.Module.compHom (Module U εU) ε.toRingHom
  letI : IsScalarTower R A (Module U εU) := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R (Module U εU) := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ : Derivation A R (Module U εU) :=
    { toLinearMap := (dLinear U εU).comp f.toLinearMap
      map_one_eq_zero' := by simp [dLinear, d] <;> rfl
      leibniz' := fun r s => by
        change d U εU (f (r * s)) = ε r • d U εU (f s) + ε s • d U εU (f r)
        rw [map_mul, d_mul]
        have he (x : R) : εU (f x) = ε x := DFunLike.congr_fun hf x
        rw [he, he] }
  change (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ.liftKaehlerDifferential
    ((TensorProduct.mk R A Ω[R⁄A] 1) (KaehlerDifferential.D A R r)) = _
  exact ((TensorProduct.isBaseChange R Ω[R⁄A] A).lift_eq
    δ.liftKaehlerDifferential (KaehlerDifferential.D A R r)).trans
      (Derivation.liftKaehlerDifferential_comp_D δ r)

/-- The coordinate differentials span the pulled-back module. -/
theorem span_range_d : Submodule.span A (Set.range (d R ε)) = ⊤ := by
  letI := ε.toAlgebra
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a ω =>
    have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D A R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    suffices ∀ a : A, a ⊗ₜ[R] ω ∈ Submodule.span A (Set.range (d R ε)) from this a
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨r, rfl⟩ := hω
      intro a
      have hd : d R ε r ∈ Submodule.span A (Set.range (d R ε)) :=
        Submodule.subset_span ⟨r, rfl⟩
      have he : a • d R ε r = a ⊗ₜ[R] KaehlerDifferential.D A R r := by
        change (a * 1) ⊗ₜ[R] KaehlerDifferential.D A R r = _
        rw [mul_one]
      rw [← he]
      exact Submodule.smul_mem _ a hd
    | zero =>
      intro a
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    | add ω θ _ _ hω hθ =>
      intro a
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ (hω a) (hθ a)
    | smul r ω _ hω =>
      intro a
      rw [← TensorProduct.smul_tmul]
      exact hω (r • a)

/-- Maps out of the identity module are determined on literal coordinate differentials. -/
@[ext] theorem linearMap_ext {M : Type*} [AddCommGroup M] [_root_.Module A M]
    (f g : Module R ε →ₗ[A] M) (h : ∀ r, f (d R ε r) = g (d R ε r)) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span A (Set.range (d R ε)) := by
    rw [span_range_d]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨r, rfl⟩ := hx; exact h r
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

theorem map_id : map R ε ε (AlgHom.id A R) (by ext; rfl) = LinearMap.id := by
  apply linearMap_ext R ε
  intro r
  simp

theorem map_comp {V : Type u} [CommRing V] [Algebra A V]
    (εU : U →ₐ[A] A) (εV : V →ₐ[A] A) (f : R →ₐ[A] U) (g : U →ₐ[A] V)
    (hf : εU.comp f = ε) (hg : εV.comp g = εU) :
    (map U εU εV g hg).comp (map R ε εU f hf) =
      map R ε εV (g.comp f) (by rw [← AlgHom.comp_assoc, hg, hf]) := by
  apply linearMap_ext R ε
  intro r
  simp

/-- A divided coordinate gives the exact factor π on pulled-back differentials. -/
theorem map_d_division (εU : U →ₐ[A] A) (f : R →ₐ[A] U) (hf : εU.comp f = ε)
    (π : A) (g : R) (x : U) (hx : f g = algebraMap A U π * x) :
    map R ε εU f hf (d R ε g) = π • d U εU x := by
  rw [map_d, hx, d_mul, d_algebraMap, εU.commutes]
  simp

end IdentityDifferential

attribute [local instance] Over.cartesianMonoidalCategory
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]

/-- Relative differentials at the same given affine group's identity. -/
abbrev identityDifferential := IdentityDifferential.Module R (counit (A := A) R)

/-- Affine comparisons that preserve identity preserve counits. -/
theorem counit_comp {U : Type u} [CommRing U] [Algebra A U]
    [GrpObj (affine (A := A) U)] (f : R →ₐ[A] U) [IsMonHom (affineMap f)] :
    (counit (A := A) U).comp f = counit (A := A) R := by
  apply (coordinatesEquiv R).symm.injective
  simp only [coordinatesEquiv, Equiv.coe_fn_symm_mk, affineMap_comp]
  simp only [counit, affineMap_coordinates]
  exact MonObj.one_comp _

/-- The identity differential map of the literal, given group comparison. -/
def identityDifferentialMap {U : Type u} [CommRing U] [Algebra A U]
    [GrpObj (affine (A := A) U)] (f : R →ₐ[A] U) [IsMonHom (affineMap f)] :
    identityDifferential (A := A) R →ₗ[A] identityDifferential (A := A) U :=
  IdentityDifferential.map R (counit (A := A) R) (counit (A := A) U) f (counit_comp R f)

@[simp] theorem identityDifferentialMap_d {U : Type u} [CommRing U] [Algebra A U]
    [GrpObj (affine (A := A) U)] (f : R →ₐ[A] U) [IsMonHom (affineMap f)] (r : R) :
    identityDifferentialMap (A := A) R f (IdentityDifferential.d R (counit (A := A) R) r) =
      IdentityDifferential.d U (counit (A := A) U) (f r) :=
  IdentityDifferential.map_d R (counit (A := A) R) (counit (A := A) U) f (counit_comp R f) r

namespace Chain
variable [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- The same saturated successor induces its identity differential map. -/
def stepDifferentialMap : identityDifferential (A := A) G.carrier →ₗ[A]
    identityDifferential (A := A) (step F k K hk π hker hπ G).carrier := by
  letI : IsMonHom (affineMap (stepMap F k K hk π hker hπ G)) :=
    stepMap_isMonHom F k K hk π hker hπ G
  exact identityDifferentialMap (A := A) G.carrier (stepMap F k K hk π hker hπ G)

@[simp] theorem stepDifferentialMap_d (r : G.carrier) :
    stepDifferentialMap F k K hk π hker hπ G (IdentityDifferential.d G.carrier (counit (A := A) G.carrier) r) =
      IdentityDifferential.d (step F k K hk π hker hπ G).carrier
        (counit (A := A) (step F k K hk π hker hπ G).carrier)
        (stepMap F k K hk π hker hπ G r) := by
  letI : IsMonHom (affineMap (stepMap F k K hk π hker hπ G)) :=
    stepMap_isMonHom F k K hk π hker hπ G
  unfold stepDifferentialMap
  exact identityDifferentialMap_d _ _ _

/-- Each integral-center generator has the exact π-divided differential relation. -/
theorem stepDifferentialMap_generator
    (j : Fin (Dilatation.generatorCount (A := A) G.carrier k K)) :
    stepDifferentialMap F k K hk π hker hπ G
      (IdentityDifferential.d G.carrier (counit (A := A) G.carrier)
        (Dilatation.generators (A := A) G.carrier k K j)) =
      π • IdentityDifferential.d (step F k K hk π hker hπ G).carrier
        (counit (A := A) (step F k K hk π hker hπ G).carrier)
        (AffineDilatation.coordinate A F G.carrier π
          (Dilatation.generators (A := A) G.carrier k K) j) := by
  letI : IsMonHom (affineMap (stepMap F k K hk π hker hπ G)) :=
    stepMap_isMonHom F k K hk π hker hπ G
  unfold stepDifferentialMap identityDifferentialMap
  apply IdentityDifferential.map_d_division
  exact (AffineDilatation.coordinate_relation A F G.carrier π
    (Dilatation.generators (A := A) G.carrier k K) j).symm

/-- Every recursively constructed stage has its finite identity module. -/
abbrev stageIdentityDifferential (m : ℕ) :=
  identityDifferential (A := A) (stage F k K hk π hker hπ G m).carrier

theorem stageIdentityDifferential_finite (m : ℕ) :
    _root_.Module.Finite A (stageIdentityDifferential F k K hk π hker hπ G m) :=
  inferInstance

/-- The finite comparison's counit is the counit, literally on coordinates. -/
theorem coordinateMap_counit (m : ℕ) :
    (counit (A := A) (stage F k K hk π hker hπ G m).carrier).comp
      (coordinateMap F k K hk π hker hπ G m) = counit (A := A) G.carrier := by
  letI : IsMonHom (affineMap (coordinateMap F k K hk π hker hπ G m)) :=
    comparison_isMonHom F k K hk π hker hπ G m
  exact counit_comp G.carrier _

/-- The finite-chain comparison induces its identity differential map. -/
def coordinateDifferentialMap (m : ℕ) : identityDifferential (A := A) G.carrier →ₗ[A]
    stageIdentityDifferential F k K hk π hker hπ G m := by
  letI : IsMonHom (affineMap (coordinateMap F k K hk π hker hπ G m)) :=
    comparison_isMonHom F k K hk π hker hπ G m
  exact identityDifferentialMap (A := A) G.carrier (coordinateMap F k K hk π hker hπ G m)

@[simp] theorem coordinateDifferentialMap_d (m : ℕ) (r : G.carrier) :
    coordinateDifferentialMap F k K hk π hker hπ G m
      (IdentityDifferential.d G.carrier (counit (A := A) G.carrier) r) =
      IdentityDifferential.d (stage F k K hk π hker hπ G m).carrier
        (counit (A := A) (stage F k K hk π hker hπ G m).carrier)
        (coordinateMap F k K hk π hker hπ G m r) := by
  letI : IsMonHom (affineMap (coordinateMap F k K hk π hker hπ G m)) :=
    comparison_isMonHom F k K hk π hker hπ G m
  unfold coordinateDifferentialMap
  exact identityDifferentialMap_d _ _ _

/-- The finite differential maps compose along the chain recursion. -/
theorem coordinateDifferentialMap_succ (m : ℕ) :
    (stepDifferentialMap F k K hk π hker hπ (stage F k K hk π hker hπ G m)).comp
      (coordinateDifferentialMap F k K hk π hker hπ G m) =
      coordinateDifferentialMap F k K hk π hker hπ G (m + 1) := by
  apply IdentityDifferential.linearMap_ext G.carrier (counit (A := A) G.carrier)
  intro r
  rw [LinearMap.comp_apply, coordinateDifferentialMap_d, stepDifferentialMap_d]
  erw [coordinateDifferentialMap_d]
  rfl

end Chain
end LocalDensityMass.AffineEtaleReduction
