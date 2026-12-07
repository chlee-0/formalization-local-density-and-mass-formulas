import LocalDensityMass.Foundations.GroupCentres.AffineEtaleCenterGroup
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusDescent

/-! Exact scalar-isomorphism formation and semilinear actions for full finite
étale centers of genuine affine groups. Proper-extension formation is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable {K L M : Type u} [Field K] [Algebra A K] [Field L] [Algebra A L]
  [Field M] [Algebra A M]
local instance descentFiberCommRing {B : Type u} [Field B] [Algebra A B] :
    CommRing (FiberRing (A := A) R B) := Algebra.TensorProduct.instCommRing
local instance descentCenterCommRing {B : Type u} [Field B] [Algebra A B] :
    CommRing (CenterRing (A := A) R B) := Ideal.Quotient.commRing _

/-- Field transport retains the finite étale algebra and integral point. -/
def Lift.map (φ : K →ₐ[A] L) (x : Lift (A := A) R K) : Lift (A := A) R L :=
  { x with reduction := φ.comp x.reduction }

theorem Lift.map_reduce (φ : K →ₐ[A] L) (x : Lift (A := A) R K) :
    (x.map R φ).reduce R = pointsMap R φ (x.reduce R) := by
  change affineMap (φ.comp x.reduction) ≫ x.point = affineMap φ ≫ (affineMap x.reduction ≫ x.point)
  rw [affineMap_comp, Category.assoc]

/-- General field maps yield inclusion of reduction families. -/
theorem map_mem (φ : K →ₐ[A] L) {y : affine (A := A) K ⟶ affine (A := A) R}
    (hy : y ∈ subgroup (A := A) R K) : pointsMap R φ y ∈ subgroup (A := A) R L := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x.map R φ, x.map_reduce R φ⟩

/-- Coefficient maps on the literal fiber algebra. -/
def fiberMap (φ : K →ₐ[A] L) : FiberRing (A := A) R K →ₐ[A] FiberRing (A := A) R L :=
  Algebra.TensorProduct.map φ (AlgHom.id A R)

theorem evaluation_fiberMap (φ : K →ₐ[A] L) (x : Lift (A := A) R K)
    (r : FiberRing (A := A) R K) :
    evaluation R L (x.map R φ) (fiberMap R φ r) = φ (evaluation R K x r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r =>
    simp only [fiberMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      evaluation_tmul, map_mul]
    rfl
  | add r s hr hs => simp only [map_add, hr, hs]

/-- Contraction under any field map gives inclusion, without formation equality. -/
theorem fiberMap_ideal_reflects (φ : K →ₐ[A] L) {r : FiberRing (A := A) R K}
    (hr : fiberMap R φ r ∈ ideal (A := A) R L) : r ∈ ideal (A := A) R K := by
  rw [mem_ideal] at hr ⊢
  intro x
  apply φ.injective
  change φ (evaluation R K x r) = φ 0
  exact (evaluation_fiberMap R φ x r).symm.trans
    ((hr (x.map R φ)).trans (map_zero φ).symm)

/-- Field-coefficient isomorphism on the tensor fiber ring. -/
def fiberEquiv (φ : K ≃ₐ[A] L) : FiberRing (A := A) R K ≃ₐ[A] FiberRing (A := A) R L :=
  Algebra.TensorProduct.congr φ (AlgEquiv.refl : R ≃ₐ[A] R)

omit [GrpObj (affine (A := A) R)] in
@[simp] theorem fiberEquiv_apply (φ : K ≃ₐ[A] L) (r : FiberRing (A := A) R K) :
    fiberEquiv R φ r = fiberMap R φ.toAlgHom r := rfl

omit [GrpObj (affine (A := A) R)] in
@[simp] theorem fiberEquiv_tmul (φ : K ≃ₐ[A] L) (k : K) (r : R) :
    fiberEquiv R φ (k ⊗ₜ[A] r) = φ k ⊗ₜ[A] r := rfl

/-- Isomorphism gives exact ideal membership; arbitrary extensions still give only reflection. -/
theorem fiberEquiv_mem_ideal (φ : K ≃ₐ[A] L) (r : FiberRing (A := A) R K) :
    fiberEquiv R φ r ∈ ideal (A := A) R L ↔ r ∈ ideal (A := A) R K := by
  constructor
  · exact fiberMap_ideal_reflects R φ.toAlgHom
  · intro hr
    have hh : fiberEquiv R φ.symm (fiberEquiv R φ r) ∈ ideal (A := A) R K := by
      change (fiberEquiv R φ).symm (fiberEquiv R φ r) ∈ ideal (A := A) R K
      simpa only [AlgEquiv.symm_apply_apply] using hr
    exact fiberMap_ideal_reflects R φ.symm.toAlgHom hh

/-- The center ideal is transported, with no formation certificate. -/
theorem fiberEquiv_map_ideal (φ : K ≃ₐ[A] L) :
    ideal (A := A) R L = (ideal (A := A) R K).map (fiberEquiv R φ).toAlgHom.toRingHom := by
  ext r
  rw [Ideal.mem_map_iff_of_surjective (fiberEquiv R φ).toAlgHom.toRingHom
    (fiberEquiv R φ).surjective]
  constructor
  · intro hr
    exact ⟨(fiberEquiv R φ).symm r,
      (fiberEquiv_mem_ideal (A := A) R φ _).mp (by simpa using hr),
      (fiberEquiv R φ).apply_symm_apply r⟩
  · rintro ⟨s, hs, rfl⟩
    exact (fiberEquiv_mem_ideal (A := A) R φ s).mpr hs

/-- Exact quotient transport under field isomorphisms, semilinear in the field coefficient. -/
def centerEquiv (φ : K ≃ₐ[A] L) : CenterRing (A := A) R K ≃ₐ[A] CenterRing (A := A) R L :=
  Ideal.quotientEquivAlg (ideal (A := A) R K) (ideal (A := A) R L) (fiberEquiv R φ) (fiberEquiv_map_ideal (A := A) R φ)

@[simp] theorem centerEquiv_quotient (φ : K ≃ₐ[A] L) (r : FiberRing (A := A) R K) :
    centerEquiv R φ (quotient (A := A) R K r) = quotient (A := A) R L (fiberEquiv R φ r) := rfl

/-- Scalar coefficients transform by the field isomorphism. -/
theorem centerEquiv_scalar (φ : K ≃ₐ[A] L) (k : K) :
    centerEquiv R φ (algebraMap K (CenterRing (A := A) R K) k) =
      algebraMap L (CenterRing (A := A) R L) (φ k) := by
  change centerEquiv R φ (quotient (A := A) R K (k ⊗ₜ[A] 1)) = _
  rw [centerEquiv_quotient, fiberEquiv_tmul]
  rfl

/-- The supplied affine group comparison coordinates are preserved literally. -/
theorem centerEquiv_universal (φ : K ≃ₐ[A] L) :
    pointsMap R (centerEquiv R φ).toAlgHom (universalPoint R K) =
      universalPoint R L := by
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap (centerEquiv R φ).toAlgHom ≫ universalPoint R K) =
    coordinates R (universalPoint R L)
  rw [coordinates_comp]
  simp only [universalPoint, coordinates_affineMap]
  ext r
  change centerEquiv R φ (quotient (A := A) R K (1 ⊗ₜ[A] r)) = quotient (A := A) R L (1 ⊗ₜ[A] r)
  rw [centerEquiv_quotient, fiberEquiv_tmul, map_one]

/-- Evaluation transport uses the same lifted integral point. -/
theorem centerEquiv_evaluation (φ : K ≃ₐ[A] L) (x : Lift (A := A) R K) (c : CenterRing (A := A) R K) :
    centerPoint R L (x.map R φ.toAlgHom) (centerEquiv R φ c) =
      φ (centerPoint R K x c) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change evaluation R L (x.map R φ.toAlgHom) (fiberMap R φ.toAlgHom r) =
    φ (evaluation R K x r)
  exact evaluation_fiberMap R φ.toAlgHom x r

@[simp] theorem centerEquiv_refl : centerEquiv R (AlgEquiv.refl : K ≃ₐ[A] K) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change centerEquiv R (AlgEquiv.refl : K ≃ₐ[A] K) (quotient (A := A) R K r) = quotient (A := A) R K r
  rw [centerEquiv_quotient]
  simp only [fiberEquiv, Algebra.TensorProduct.congr_refl]
  rfl

/-- The quotient transports satisfy the composition law. -/
theorem centerEquiv_trans (φ : K ≃ₐ[A] L) (ψ : L ≃ₐ[A] M) :
    centerEquiv R (φ.trans ψ) = (centerEquiv R φ).trans (centerEquiv R ψ) := by
  apply AlgEquiv.ext
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change centerEquiv R (φ.trans ψ) (quotient (A := A) R K r) =
    centerEquiv R ψ (centerEquiv R φ (quotient (A := A) R K r))
  simp only [centerEquiv_quotient]
  apply congrArg (quotient (A := A) R M)
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r => rfl
  | add r s hr hs => simp only [map_add, hr, hs]

@[simp] theorem centerEquiv_symm (φ : K ≃ₐ[A] L) :
    centerEquiv R φ.symm = (centerEquiv R φ).symm := by
  apply AlgEquiv.ext
  intro c
  apply (centerEquiv R φ).injective
  have h := AlgEquiv.congr_fun (centerEquiv_trans R φ.symm φ) c
  rw [AlgEquiv.symm_trans_self, centerEquiv_refl] at h
  change c = (centerEquiv R φ) ((centerEquiv R φ.symm) c) at h
  exact h.symm.trans ((centerEquiv R φ).apply_symm_apply c).symm

/-- Semilinear action on the same quotient; fixed-field descent is separate. -/
def centerAut : (K ≃ₐ[A] K) →* (CenterRing (A := A) R K ≃ₐ[A] CenterRing (A := A) R K) where
  toFun := centerEquiv R
  map_one' := centerEquiv_refl R
  map_mul' φ ψ := centerEquiv_trans R ψ φ


end LocalDensityMass.AffineEtaleReduction
