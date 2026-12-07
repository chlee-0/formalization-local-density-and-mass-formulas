import LocalDensityMass.Foundations.LocalFields.LocalEtaleFraction
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.TensorReflection

/-! Scalar lattices and canonical pairing lattices. All coordinates use
 the Gram matrix. The image submodules are not saturated. -/
noncomputable section
open Module TensorProduct
namespace LocalDensityMass.BasedLattice
variable {A F O E : Type*} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing O] [IsDomain O] [Algebra A O]
    [Field E] [Algebra O E] [IsFractionRing O E] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The scalar Gram defines a lattice over the receiving fraction field. -/
def receivingLattice (hinj : Function.Injective (algebraMap A O)) : BasedLattice O E n where
  rank_pos := L.rank_pos
  gram := L.gram.map (algebraMap A O)
  gram_symmetric := L.gram_symmetric.map _
  generic_det_ne_zero := by
    have hA : L.gram.det ≠ 0 := by
      intro h
      apply L.generic_det_ne_zero
      simpa only [RingHom.mapMatrix_apply, h, map_zero] using
        (RingHom.map_det (algebraMap A F) L.gram).symm
    have hO : (L.gram.map (algebraMap A O)).det ≠ 0 := by
      rw [← show (algebraMap A O) L.gram.det = (L.gram.map (algebraMap A O)).det from by
        simpa only [RingHom.mapMatrix_apply] using RingHom.map_det (algebraMap A O) L.gram]
      exact fun h => hA (hinj (h.trans (map_zero _).symm))
    rw [← show (algebraMap O E) (L.gram.map (algebraMap A O)).det =
        ((L.gram.map (algebraMap A O)).map (algebraMap O E)).det from by
      simpa only [RingHom.mapMatrix_apply] using
        RingHom.map_det (algebraMap O E) (L.gram.map (algebraMap A O))]
    exact fun h => hO (IsFractionRing.injective O E (h.trans (map_zero _).symm))

variable (hinj : Function.Injective (algebraMap A O))

/-- Integral coefficient vectors retain every pairing coefficient. -/
theorem receivingLattice_h_map (x y : Fin n → A) :
    (L.receivingLattice (E := E) hinj).h (fun k => algebraMap A O (x k))
      (fun k => algebraMap A O (y k)) = algebraMap A O (L.h x y) := by
  simp [h, receivingLattice, Matrix.toBilin'_apply, map_sum, map_mul]

/-- The quadratic polynomial, rather than just its polar, is retained. -/
theorem receivingLattice_Q_map (x : Fin n → A) :
    (L.receivingLattice (E := E) hinj).Q (fun k => algebraMap A O (x k)) =
      algebraMap A O (L.Q x) := L.receivingLattice_h_map hinj x x

/-- The standard tensor coordinate equivalence retains every coefficient. -/
def scalarCoordinates (_L : BasedLattice A F n) : O ⊗[A] (Fin n → A) ≃ₗ[O] (Fin n → O) :=
  TensorProduct.piScalarRight A O O (Fin n)

omit [IsDomain O] in
@[simp] theorem scalarCoordinates_tmul (s : O) (x : Fin n → A) :
    L.scalarCoordinates (s ⊗ₜ[A] x) = fun k => algebraMap A O (x k) * s := by
  simp [scalarCoordinates, Algebra.smul_def]

/-- Inclusion of any canonical submodule into scalar coordinates. -/
def scalarSubmoduleMap (M : Submodule A (Fin n → A)) :
    O ⊗[A] M →ₗ[O] (Fin n → O) :=
  L.scalarCoordinates.toLinearMap.comp (M.subtype.baseChange O)

omit [IsDomain O] in
@[simp] theorem scalarSubmoduleMap_tmul (M : Submodule A (Fin n → A)) (s : O) (x : M) :
    L.scalarSubmoduleMap M (s ⊗ₜ[A] x) = fun k => algebraMap A O (x.val k) * s := by
  simp [scalarSubmoduleMap, LinearMap.baseChange_tmul]

/-- Pairing against an arbitrary scalar vector is determined by the old columns. -/
theorem receivingLattice_h_map_left (x : Fin n → A) (y : Fin n → O) :
    (L.receivingLattice (E := E) hinj).h (fun k => algebraMap A O (x k)) y =
      ∑ j, algebraMap A O (L.h x (Pi.single j 1)) * y j := by
  simp only [h, receivingLattice, Matrix.toBilin'_apply, Matrix.map_apply,
    Pi.single_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, map_sum, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

/-- Pairing-lattice vectors satisfy every receiving pairing condition. -/
theorem receivingLattice_pairing_map_mem (π : A) (i : ℕ)
    (x : L.pairingLattice π i) :
    (fun k => algebraMap A O (x.val k)) ∈
      (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i := by
  intro y
  rw [L.receivingLattice_h_map_left]
  apply Finset.dvd_sum
  intro j _
  obtain ⟨a, ha⟩ := x.property (Pi.single j 1)
  refine dvd_mul_of_dvd_left ?_ (y j)
  use algebraMap A O a
  simpa [map_mul, map_pow, map_ofNat] using congrArg (algebraMap A O) ha

/-- Each coordinate of a scalar vector is decomposed in the same integral basis. -/
def scalarCoefficient (_L : BasedLattice A F n) {ι : Type*} (b : Basis ι A O) (x : Fin n → O) (j : ι) : Fin n → A :=
  fun k => b.repr (x k) j

/-- The whole pairing descends under every integral coefficient functional. -/
theorem scalarCoefficient_pairing {ι : Type*} (b : Basis ι A O)
    (x : Fin n → O) (y : Fin n → A) (j : ι) :
    b.repr ((L.receivingLattice (E := E) hinj).h x (fun k => algebraMap A O (y k))) j =
      L.h (L.scalarCoefficient b x j) y := by
  simp only [h, receivingLattice, Matrix.toBilin'_apply, Matrix.map_apply,
    map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, scalarCoefficient]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hs : x k * algebraMap A O (L.gram k l) * algebraMap A O (y l) =
      (L.gram k l * y l) • x k := by simp [Algebra.smul_def]; ring
  rw [hs, map_smul]
  simp [smul_eq_mul]
  ring

/-- Pairing membership descends coefficient by coefficient, without saturation. -/
theorem scalarCoefficient_pairing_mem {ι : Type*} (b : Basis ι A O) (π : A) (i : ℕ)
    (x : (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i) (j : ι) :
    L.scalarCoefficient b x.val j ∈ L.pairingLattice π i := by
  intro y
  obtain ⟨a, ha⟩ := x.property (fun k => algebraMap A O (y k))
  use b.repr a j
  rw [← L.scalarCoefficient_pairing (E := E) hinj b x.val y j, ha]
  change b.repr (algebraMap A O π ^ i * a) j = _
  rw [← map_pow]
  rw [← Algebra.smul_def]
  simp [map_smul, smul_eq_mul]

/-- The source pairing lattice equals the tensor image for every finite
free integral scalar algebra. No supplied image or kernel equality is needed. -/
theorem receivingLattice_pairing_range {ι : Type*} [Fintype ι] (b : Basis ι A O)
    (π : A) (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.pairingLattice π i)) =
      (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i := by
  classical
  apply le_antisymm
  · rintro x ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa using Submodule.add_mem _ hx hy
    | tmul s v =>
      have h := ((L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i).smul_mem s
        (L.receivingLattice_pairing_map_mem hinj π i v)
      change (fun k => s * algebraMap A O (v.val k)) ∈
        (L.receivingLattice (E := E) hinj).pairingLattice (algebraMap A O π) i at h
      simpa only [scalarSubmoduleMap_tmul, mul_comm] using h
  · intro x hx
    let v : ι → L.pairingLattice π i := fun j =>
      ⟨L.scalarCoefficient b x j, L.scalarCoefficient_pairing_mem hinj b π i ⟨x, hx⟩ j⟩
    refine ⟨∑ j, b j ⊗ₜ[A] v j, ?_⟩
    ext k
    simp only [map_sum, scalarSubmoduleMap_tmul, Finset.sum_apply, v, scalarCoefficient]
    simpa [Algebra.smul_def] using b.sum_repr (x k)

/-- Norm-lattice vectors retain the quadratic divisibility condition. -/
theorem receivingLattice_norm_map_mem (π : A) (i : ℕ) (x : L.normLattice π i) :
    (fun k => algebraMap A O (x.val k)) ∈
      (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i := by
  refine ⟨L.receivingLattice_pairing_map_mem hinj π i ⟨x.val, x.property.1⟩, ?_⟩
  rw [L.receivingLattice_Q_map]
  obtain ⟨a, ha⟩ := x.property.2
  use algebraMap A O a
  simpa [map_mul, map_pow, map_ofNat] using congrArg (algebraMap A O) ha

/-- The literal tensor norm image is contained in the receiving norm lattice. -/
theorem receivingLattice_norm_range_le (π : A) (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice π i)) ≤
      (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i := by
  rintro x ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa using Submodule.add_mem _ hx hy
  | tmul s v =>
    have h := ((L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i).smul_mem s
      (L.receivingLattice_norm_map_mem hinj π i v)
    change (fun k => s * algebraMap A O (v.val k)) ∈
      (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O π) i at h
    simpa only [scalarSubmoduleMap_tmul, mul_comm] using h
/-- Both tensor arguments retain the entire bilinear polynomial. -/
theorem scalarCoordinates_pairing (x y : O ⊗[A] (Fin n → A)) :
    (L.receivingLattice (E := E) hinj).h (L.scalarCoordinates x) (L.scalarCoordinates y) =
      L.tensorPairing (T := O) x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t w =>
      have hs : L.scalarCoordinates (s ⊗ₜ[A] v) = s • (fun k => algebraMap A O (v k)) := by
        ext k; simp [scalarCoordinates_tmul, mul_comm]
      have ht : L.scalarCoordinates (t ⊗ₜ[A] w) = t • (fun k => algebraMap A O (w k)) := by
        ext k; simp [scalarCoordinates_tmul, mul_comm]
      rw [hs, ht]
      simp only [map_smul, LinearMap.smul_apply, L.receivingLattice_h_map hinj,
        tensorPairing, LinearMap.BilinForm.baseChange_tmul, smul_eq_mul]
      simp only [Algebra.smul_def]
      ring

omit [IsDomain O] in
/-- Flat scalar extension preserves the submodule inclusion. -/
theorem scalarSubmoduleMap_injective [Module.Flat A O] (M : Submodule A (Fin n → A)) :
    Function.Injective (L.scalarSubmoduleMap (O := O) M) := by
  apply L.scalarCoordinates.injective.comp
  simpa only [LinearMap.baseChange_eq_ltensor] using
    Module.Flat.lTensor_preserves_injective_linearMap (M.subtype) Subtype.val_injective

variable {T : Type*} [CommRing T] [Algebra A T] [Algebra O T] [IsScalarTower A O T]

/-- Both Gram scalar paths agree on every coefficient. -/
theorem receivingLattice_gram_map :
    (L.receivingLattice (E := E) hinj).gram.map (algebraMap O T) =
      L.gram.map (algebraMap A T) := by
  ext j k
  exact (IsScalarTower.algebraMap_apply A O T (L.gram j k)).symm

/-- Rebase the same full isometry point group for every receiving algebra,
keeping both matrices and the complete Gram equation. -/
def receivingPointEquiv : NaiveOrthogonal.Point L.gram T ≃*
    NaiveOrthogonal.Point (L.receivingLattice (E := E) hinj).gram T where
  toFun x :=
    { matrix := x.matrix
      inverse := x.inverse
      mul_inverse := x.mul_inverse
      inverse_mul := x.inverse_mul
      gram_eq := by rw [L.receivingLattice_gram_map hinj]; exact x.gram_eq }
  invFun x :=
    { matrix := x.matrix
      inverse := x.inverse
      mul_inverse := x.mul_inverse
      inverse_mul := x.inverse_mul
      gram_eq := by rw [← L.receivingLattice_gram_map (E := E) hinj]; exact x.gram_eq }
  left_inv x := by apply NaiveOrthogonal.Point.ext L.gram <;> rfl
  right_inv x := by apply NaiveOrthogonal.Point.ext _ <;> rfl
  map_mul' x y := by apply NaiveOrthogonal.Point.ext _ <;> rfl

@[simp] theorem receivingPointEquiv_matrix (x : NaiveOrthogonal.Point L.gram T) :
    (L.receivingPointEquiv (E := E) hinj x).matrix = x.matrix := rfl

@[simp] theorem receivingPointEquiv_inverse (x : NaiveOrthogonal.Point L.gram T) :
    (L.receivingPointEquiv (E := E) hinj x).inverse = x.inverse := rfl

end LocalDensityMass.BasedLattice
