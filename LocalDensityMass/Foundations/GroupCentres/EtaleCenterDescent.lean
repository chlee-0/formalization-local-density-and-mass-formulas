import LocalDensityMass.Foundations.GroupCentres.EtaleReductionCenter
import Mathlib.FieldTheory.Finite.Basic

/-! Exact field-isomorphism formation and semilinear descent data for the same
full finite étale center. This proves neither general field-extension formation
nor fixed-field/Galois descent. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable {K L M : Type u} [Field K] [Algebra A K] [Field L] [Algebra A L]
  [Field M] [Algebra A M]
local instance descentFiberCommRing {B : Type u} [Field B] [Algebra A B] :
    CommRing (FiberRing H F B) := Algebra.TensorProduct.instCommRing
local instance descentCenterCommRing {B : Type u} [Field B] [Algebra A B] :
    CommRing (CenterRing H F B) := Ideal.Quotient.commRing _

/-- Field-coefficient isomorphism on the tensor fiber ring. -/
def fiberEquiv (φ : K ≃ₐ[A] L) : FiberRing H F K ≃ₐ[A] FiberRing H F L :=
  Algebra.TensorProduct.congr φ (AlgEquiv.refl : CoordinateRing H F ≃ₐ[A] CoordinateRing H F)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem fiberEquiv_apply (φ : K ≃ₐ[A] L) (r : FiberRing H F K) :
    fiberEquiv H F φ r = fiberMap H F φ.toAlgHom r := rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem fiberEquiv_tmul (φ : K ≃ₐ[A] L) (k : K) (r : CoordinateRing H F) :
    fiberEquiv H F φ (k ⊗ₜ[A] r) = φ k ⊗ₜ[A] r := rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Isomorphism gives exact ideal membership; arbitrary extensions still give only reflection. -/
theorem fiberEquiv_mem_ideal (φ : K ≃ₐ[A] L) (r : FiberRing H F K) :
    fiberEquiv H F φ r ∈ ideal H F L ↔ r ∈ ideal H F K := by
  constructor
  · exact fiberMap_ideal_reflects H F φ.toAlgHom
  · intro hr
    have hh : fiberEquiv H F φ.symm (fiberEquiv H F φ r) ∈ ideal H F K := by
      change (fiberEquiv H F φ).symm (fiberEquiv H F φ r) ∈ ideal H F K
      simpa only [AlgEquiv.symm_apply_apply] using hr
    exact fiberMap_ideal_reflects H F φ.symm.toAlgHom hh

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The center ideal is transported, with no formation certificate. -/
theorem fiberEquiv_map_ideal (φ : K ≃ₐ[A] L) :
    ideal H F L = (ideal H F K).map (fiberEquiv H F φ).toAlgHom.toRingHom := by
  ext r
  rw [Ideal.mem_map_iff_of_surjective (fiberEquiv H F φ).toAlgHom.toRingHom
    (fiberEquiv H F φ).surjective]
  constructor
  · intro hr
    exact ⟨(fiberEquiv H F φ).symm r,
      (fiberEquiv_mem_ideal H F φ _).mp (by simpa using hr),
      (fiberEquiv H F φ).apply_symm_apply r⟩
  · rintro ⟨s, hs, rfl⟩
    exact (fiberEquiv_mem_ideal H F φ s).mpr hs

/-- Exact quotient transport under field isomorphisms, semilinear in the field coefficient. -/
def centerEquiv (φ : K ≃ₐ[A] L) : CenterRing H F K ≃ₐ[A] CenterRing H F L :=
  Ideal.quotientEquivAlg (ideal H F K) (ideal H F L) (fiberEquiv H F φ) (fiberEquiv_map_ideal H F φ)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerEquiv_quotient (φ : K ≃ₐ[A] L) (r : FiberRing H F K) :
    centerEquiv H F φ (quotient H F K r) = quotient H F L (fiberEquiv H F φ r) := rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Scalar coefficients transform by the field isomorphism. -/
theorem centerEquiv_scalar (φ : K ≃ₐ[A] L) (k : K) :
    centerEquiv H F φ (algebraMap K (CenterRing H F K) k) =
      algebraMap L (CenterRing H F L) (φ k) := by
  change centerEquiv H F φ (quotient H F K (k ⊗ₜ[A] 1)) = _
  rw [centerEquiv_quotient, fiberEquiv_tmul]
  rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The h comparison coordinates are preserved literally. -/
theorem centerEquiv_universal (φ : K ≃ₐ[A] L) :
    Point.map H F (centerEquiv H F φ).toAlgHom (universalPoint H F K) =
      universalPoint H F L := by
  apply Point.ext H F
  ext r
  change centerEquiv H F φ (quotient H F K (1 ⊗ₜ[A] r)) =
    quotient H F L (1 ⊗ₜ[A] r)
  rw [centerEquiv_quotient, fiberEquiv_tmul, map_one]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Evaluation transport uses the same lifted integral point. -/
theorem centerEquiv_evaluation (φ : K ≃ₐ[A] L) (x : Lift H F K) (c : CenterRing H F K) :
    centerPoint H F L (x.map H F φ.toAlgHom) (centerEquiv H F φ c) =
      φ (centerPoint H F K x c) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change evaluation H F L (x.map H F φ.toAlgHom) (fiberMap H F φ.toAlgHom r) =
    φ (evaluation H F K x r)
  exact evaluation_fiberMap H F φ.toAlgHom x r

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerEquiv_refl : centerEquiv H F (AlgEquiv.refl : K ≃ₐ[A] K) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change centerEquiv H F (AlgEquiv.refl : K ≃ₐ[A] K) (quotient H F K r) = quotient H F K r
  rw [centerEquiv_quotient]
  simp only [fiberEquiv, Algebra.TensorProduct.congr_refl]
  rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The quotient transports satisfy the composition law. -/
theorem centerEquiv_trans (φ : K ≃ₐ[A] L) (ψ : L ≃ₐ[A] M) :
    centerEquiv H F (φ.trans ψ) = (centerEquiv H F φ).trans (centerEquiv H F ψ) := by
  apply AlgEquiv.ext
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change centerEquiv H F (φ.trans ψ) (quotient H F K r) =
    centerEquiv H F ψ (centerEquiv H F φ (quotient H F K r))
  simp only [centerEquiv_quotient]
  apply congrArg (quotient H F M)
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r => rfl
  | add r s hr hs => simp only [map_add, hr, hs]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerEquiv_symm (φ : K ≃ₐ[A] L) :
    centerEquiv H F φ.symm = (centerEquiv H F φ).symm := by
  apply AlgEquiv.ext
  intro c
  apply (centerEquiv H F φ).injective
  have h := AlgEquiv.congr_fun (centerEquiv_trans H F φ.symm φ) c
  rw [AlgEquiv.symm_trans_self, centerEquiv_refl] at h
  change c = (centerEquiv H F φ) ((centerEquiv H F φ.symm) c) at h
  exact h.symm.trans ((centerEquiv H F φ).apply_symm_apply c).symm

/-- Semilinear action on the same quotient; fixed-field descent is separate. -/
def centerAut : (K ≃ₐ[A] K) →* (CenterRing H F K ≃ₐ[A] CenterRing H F K) where
  toFun := centerEquiv H F
  map_one' := centerEquiv_refl H F
  map_mul' φ ψ := centerEquiv_trans H F ψ φ

/-- Field isomorphisms give a group equivalence of the full reduction families. -/
def reductionEquiv (φ : K ≃ₐ[A] L) : subgroup H F K ≃* subgroup H F L where
  toFun x := ⟨Point.map H F φ.toAlgHom x.val, (map_mem_iff H F φ x.val).mpr x.property⟩
  invFun x := ⟨Point.map H F φ.symm.toAlgHom x.val,
    (map_mem_iff H F φ.symm x.val).mpr x.property⟩
  left_inv x := Subtype.ext ((Point.mapEquiv H F φ).left_inv x.val)
  right_inv x := Subtype.ext ((Point.mapEquiv H F φ).right_inv x.val)
  map_mul' x y := Subtype.ext ((Point.mapHom H F φ.toAlgHom).map_mul x.val y.val)

/-- Derived automorphism action on h reduced points, with exact group laws. -/
def reductionAut : (K ≃ₐ[A] K) →* (subgroup H F K ≃* subgroup H F K) where
  toFun := reductionEquiv H F
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    rfl
  map_mul' φ ψ := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    rfl

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Residue automorphisms preserve the composed A-scalar map. -/
def residueFieldAut (D : DyadicBase A κ) (K : Type u) [Field K] [Algebra κ K] :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    (K ≃ₐ[κ] K) →* (K ≃ₐ[A] K) := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  refine { toFun := fun σ => AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) ?_
           map_one' := ?_
           map_mul' := ?_ }
  · intro a
    exact σ.commutes (D.reduction a)
  · apply AlgEquiv.ext
    intro k
    rfl
  · intro σ τ
    apply AlgEquiv.ext
    intro k
    rfl

/-- The same full-family center has its derived residue semilinear action. -/
def residueEtaleCenterAut (L : BasedLattice A F n) (D : DyadicBase A κ)
    (K : Type u) [Field K] [Algebra κ K] :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    (K ≃ₐ[κ] K) →* (CenterRing L.gram F K ≃ₐ[A] CenterRing L.gram F K) := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  exact (centerAut L.gram F).comp (residueFieldAut D K)

/-- Exact invariance of the geometric ideal under every residue automorphism. -/
theorem residueEtaleCenterIdeal_stable (L : BasedLattice A F n) (D : DyadicBase A κ)
    (K : Type u) [Field K] [Algebra κ K] (σ : K ≃ₐ[κ] K) :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    ∀ r : FiberRing L.gram F K,
      fiberEquiv L.gram F (residueFieldAut D K σ) r ∈ ideal L.gram F K ↔
        r ∈ ideal L.gram F K := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  exact fiberEquiv_mem_ideal L.gram F (residueFieldAut D K σ)

/-- Arithmetic Frobenius acts on the ambient center. No fixed-field descent inferred. -/
def geometricEtaleCenterFrobenius (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    CenterRing L.gram F (AlgebraicClosure κ) ≃ₐ[A] CenterRing L.gram F (AlgebraicClosure κ) :=
  residueEtaleCenterAut L D (AlgebraicClosure κ)
    (FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ))

/-- The full reduced h family carries the ambient Galois action. -/
def geometricEtaleReductionAut (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ((AlgebraicClosure κ) ≃ₐ[κ] (AlgebraicClosure κ)) →*
      (subgroup L.gram F (AlgebraicClosure κ) ≃* subgroup L.gram F (AlgebraicClosure κ)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact (reductionAut L.gram F).comp (residueFieldAut D (AlgebraicClosure κ))

/-- Arithmetic Frobenius changes the literal center scalar by the q-th power. -/
theorem geometricEtaleCenterFrobenius_scalar (L : BasedLattice A F n) (D : DyadicBase A κ)
    (k : AlgebraicClosure κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    geometricEtaleCenterFrobenius L D
      ((algebraMap (AlgebraicClosure κ) (CenterRing L.gram F (AlgebraicClosure κ)) :
        AlgebraicClosure κ →+* CenterRing L.gram F (AlgebraicClosure κ)) k) =
      (algebraMap (AlgebraicClosure κ) (CenterRing L.gram F (AlgebraicClosure κ)) :
        AlgebraicClosure κ →+* CenterRing L.gram F (AlgebraicClosure κ))
        (k ^ Fintype.card κ) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact centerEquiv_scalar L.gram F
    (residueFieldAut D (AlgebraicClosure κ)
      (FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ))) k

end LocalDensityMass.BasedLattice
