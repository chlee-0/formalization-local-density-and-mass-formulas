import LocalDensityMass.Manuscript.Section04.ReflectionFamilySmoothness
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! Base change of the represented reflection open. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.PrincipalOpen
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}
variable (p : MvPolynomial (Fin n) A)

theorem mapped_evaluation (f : MvPolynomial (Fin n) A) :
    MvPolynomial.aeval (fun j => algebraMap (MvPolynomial (Fin n) T)
      (Localization.Away (MvPolynomial.map (algebraMap A T) p)) (MvPolynomial.X j)) f =
      algebraMap _ _ (MvPolynomial.map (algebraMap A T) f) := by
  have h : MvPolynomial.aeval (fun j => algebraMap (MvPolynomial (Fin n) T)
      (Localization.Away (MvPolynomial.map (algebraMap A T) p)) (MvPolynomial.X j)) =
      (Algebra.algHom A (MvPolynomial (Fin n) T)
        (Localization.Away (MvPolynomial.map (algebraMap A T) p))).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId A T)) := by
    ext j
    simp
    rfl
  exact congrArg (fun g => g f) h

/-- Extend the coordinate inclusion to the principal localization after scalar extension. -/
def coefficientMap : Localization.Away p →ₐ[A]
    Localization.Away (MvPolynomial.map (algebraMap A T) p) :=
  lift p ⟨fun j => algebraMap _ _ (MvPolynomial.X j), by
    rw [mapped_evaluation]
    exact IsLocalization.Away.algebraMap_isUnit _⟩

@[simp] theorem coefficientMap_algebraMap (f : MvPolynomial (Fin n) A) :
    coefficientMap (T := T) p (algebraMap _ _ f) =
      algebraMap _ _ (MvPolynomial.map (algebraMap A T) f) := by
  rw [coefficientMap, lift_algebraMap]
  exact mapped_evaluation p f

/-- The canonical scalar-extension map into the mapped-polynomial localization. -/
def baseChangeMap : T ⊗[A] Localization.Away p →ₐ[T]
    Localization.Away (MvPolynomial.map (algebraMap A T) p) :=
  Algebra.TensorProduct.lift (Algebra.ofId T _) (coefficientMap p)
    (fun _ _ => Commute.all _ _)

/-- The inverse is localized evaluation at the tensor coordinate classes. -/
def baseChangeInv : Localization.Away (MvPolynomial.map (algebraMap A T) p) →ₐ[T]
    T ⊗[A] Localization.Away p :=
  lift (MvPolynomial.map (algebraMap A T) p)
    ⟨fun j => (1 : T) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A)
      (Localization.Away p) (MvPolynomial.X j)), by
    have he : MvPolynomial.aeval
        (fun j => (1 : T) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A)
          (Localization.Away p) (MvPolynomial.X j)))
        (MvPolynomial.map (algebraMap A T) p) =
        Algebra.TensorProduct.includeRight (algebraMap _ _ p) := by
      rw [MvPolynomial.aeval_map_algebraMap]
      have h : (MvPolynomial.aeval
          (fun j => (1 : T) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A)
            (Localization.Away p) (MvPolynomial.X j))) :
            MvPolynomial (Fin n) A →ₐ[A] T ⊗[A] Localization.Away p) =
          (Algebra.TensorProduct.includeRight (R := A) (A := T)
            (B := Localization.Away p)).comp (Algebra.algHom A _ _) := by
        ext j
        simp
        rfl
      exact congrArg (fun g => g p) h
    rw [he]
    exact (IsLocalization.Away.algebraMap_isUnit p).map
      Algebra.TensorProduct.includeRight⟩

@[simp] theorem baseChangeInv_algebraMap (f : MvPolynomial (Fin n) T) :
    baseChangeInv p (algebraMap _ _ f) =
      MvPolynomial.aeval (fun j => (1 : T) ⊗ₜ[A]
        (algebraMap (MvPolynomial (Fin n) A) (Localization.Away p) (MvPolynomial.X j))) f :=
  lift_algebraMap _ _ f

@[simp] theorem baseChangeMap_tmul (t : T) (r : Localization.Away p) :
    baseChangeMap p (t ⊗ₜ[A] r) =
      algebraMap T _ t * coefficientMap p r := rfl

/-- Localization of finite polynomial coordinates commutes with arbitrary scalar extension. -/
def baseChangeEquiv : T ⊗[A] Localization.Away p ≃ₐ[T]
    Localization.Away (MvPolynomial.map (algebraMap A T) p) :=
  AlgEquiv.ofAlgHom (baseChangeMap (T := T) p) (baseChangeInv (T := T) p)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.map (algebraMap A T) p))
      apply MvPolynomial.algHom_ext
      intro j
      change baseChangeMap (T := T) p (baseChangeInv (T := T) p (algebraMap _ _ (MvPolynomial.X j))) =
        algebraMap _ _ (MvPolynomial.X j)
      rw [baseChangeInv_algebraMap, MvPolynomial.aeval_X, baseChangeMap_tmul,
        coefficientMap_algebraMap, MvPolynomial.map_X, map_one, one_mul])
    (by
      apply Algebra.TensorProduct.ext
      · ext
      apply IsLocalization.algHom_ext (Submonoid.powers p)
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply,
        baseChangeMap_tmul, map_one, one_mul, AlgHom.id_apply]
      change baseChangeInv (T := T) p (coefficientMap (T := T) p
        (algebraMap (MvPolynomial (Fin n) A) (Localization.Away p) (MvPolynomial.X j))) =
        (1 : T) ⊗ₜ[A] (algebraMap _ _ (MvPolynomial.X j))
      rw [coefficientMap_algebraMap, MvPolynomial.map_X,
        baseChangeInv_algebraMap, MvPolynomial.aeval_X])

end LocalDensityMass.PrincipalOpen

namespace LocalDensityMass.PrincipalOpen
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- The ring comparison takes each tensor coordinate to the corresponding localized coordinate. -/
theorem baseChangeEquiv_tmul_algebraMap (p : MvPolynomial (Fin n) A)
    (t : T) (f : MvPolynomial (Fin n) A) :
    baseChangeEquiv p (t ⊗ₜ[A] (algebraMap _ _ f)) =
      algebraMap T _ t * algebraMap _ _ (MvPolynomial.map (algebraMap A T) f) := by
  change baseChangeMap (T := T) p (t ⊗ₜ[A] (algebraMap _ _ f)) = _
  rw [baseChangeMap_tmul, coefficientMap_algebraMap]

end LocalDensityMass.PrincipalOpen

namespace LocalDensityMass.BasedLattice
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
universe u v
variable {A : Type u} {F : Type v} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- The reflection coordinate ring after any scalar extension is the mapped-polynomial open. -/
def reflectionOpenBaseChangeEquiv (T : Type*) [CommRing T] [Algebra A T] :
    T ⊗[A] L.ReflectionOpenRing π i hπ ≃ₐ[T]
      Localization.Away (MvPolynomial.map (algebraMap A T) (L.reflectionPolynomial π i hπ)) :=
  PrincipalOpen.baseChangeEquiv _

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Every field base change of a supported reflection open is a nonzero domain. -/
theorem reflectionOpenBaseChange_domain (j : ℕ) (hj : j ∈ L.residualIndices D)
    (K : Type*) [Field K] [Algebra A K] :
    IsDomain (K ⊗[A] L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero) := by
  letI := L.reflectionPolynomialOpen_domain D j hj (algebraMap A K)
  exact (L.reflectionOpenBaseChangeEquiv D.uniformizer j D.uniformizer_irreducible.ne_zero K).toMulEquiv.isDomain _

/-- Geometric integrality of the structure morphism, including its special fiber. -/
theorem reflectionOpenProjection_geometricallyIntegral (j : ℕ)
    (hj : j ∈ L.residualIndices D) :
    GeometricallyIntegral (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) := by
  constructor
  intro K _ y Z fst snd h
  let f : A →+* K := (Spec.preimage y).hom
  letI : Algebra A K := f.toAlgebra
  have hy : y = Spec.map (CommRingCat.ofHom (algebraMap A K)) :=
    (Spec.map_preimage y).symm
  let R := L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero
  letI : IsDomain (K ⊗[A] R) := L.reflectionOpenBaseChange_domain D j hj K
  letI : IsDomain (R ⊗[A] K) :=
    (Algebra.TensorProduct.comm A R K).toMulEquiv.isDomain _
  have hi : IsIntegral (pullback (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) y) := by
    have hi' : IsIntegral (pullback (L.reflectionOpenProjection D.uniformizer j
        D.uniformizer_irreducible.ne_zero) (Spec.map (CommRingCat.ofHom (algebraMap A K)))) := by
      let e := pullbackSpecIso A R K
      have he : IsIso e.inv := ⟨⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩
      exact @IsIntegral.of_isIso _ _ inferInstance e.inv he
    exact (congrArg (fun v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) =>
      IsIntegral (pullback (L.reflectionOpenProjection D.uniformizer j
        D.uniformizer_irreducible.ne_zero) v)) hy).mpr hi'
  letI := hi
  exact IsIntegral.of_isIso h.isoPullback.inv

/-- The literal pullback to every field, in particular kappa, is integral and nonempty. -/
theorem reflectionOpen_fieldFiber_integral (j : ℕ) (hj : j ∈ L.residualIndices D)
    (K : Type u) [Field K] (f : A →+* K) :
    IsIntegral (pullback (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) (Spec.map (CommRingCat.ofHom f))) := by
  letI := L.reflectionOpenProjection_geometricallyIntegral D j hj
  exact GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

/-- The special-fiber tensor algebra uses the reduction map, with no extra algebra data. -/
def reflectionOpenResidueEquiv (j : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    κ ⊗[A] L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero ≃ₐ[κ]
      Localization.Away (MvPolynomial.map D.reduction
        (L.reflectionPolynomial D.uniformizer j D.uniformizer_irreducible.ne_zero)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.reflectionOpenBaseChangeEquiv _ _ _ κ

/-- Geometric integrality persists on the literal field pullback structure map. -/
theorem reflectionOpen_fieldFiber_geometricallyIntegral (j : ℕ)
    (hj : j ∈ L.residualIndices D) (K : Type u) [Field K] (f : A →+* K) :
    GeometricallyIntegral (pullback.snd (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) (Spec.map (CommRingCat.ofHom f))) := by
  letI := L.reflectionOpenProjection_geometricallyIntegral D j hj
  infer_instance

/-- Nonemptiness of the field fiber follows from integrality, without a residual-polar nondegeneracy premise. -/
theorem reflectionOpen_fieldFiber_nonempty (j : ℕ) (hj : j ∈ L.residualIndices D)
    (K : Type u) [Field K] (f : A →+* K) :
    Nonempty (pullback (L.reflectionOpenProjection D.uniformizer j
      D.uniformizer_irreducible.ne_zero) (Spec.map (CommRingCat.ofHom f)) : Scheme) := by
  letI := L.reflectionOpen_fieldFiber_integral D j hj K f
  infer_instance

end LocalDensityMass.BasedLattice
