import LocalDensityMass.Foundations.LatticeTheory.GenericScaledLog
import LocalDensityMass.Foundations.AffineGeometry.Points.GenericNormPoint

/-! Source logarithmic tensor sentence on same B_s tensor square.
The exact coefficient map retains R on the left and every tensor leg. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
section TensorSquare
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {n : ℕ}

private def originalTensorSquareMap (M : Submodule A (Fin n → A)) :
    R ⊗[A] (M ⊗[A] M) →ₗ[R] Matrix (Fin n) (Fin n) R := by
  let c : M →ₗ[A] (Fin n → R) := LinearMap.pi fun j =>
    (Algebra.linearMap A R).comp ((LinearMap.proj j).comp M.subtype)
  exact LinearMap.liftBaseChange R
    (TensorProduct.lift ((vecMulVecBilin A A).compl₁₂ c c))

private theorem originalTensorSquareMap_tmul (M : Submodule A (Fin n → A))
    (r : R) (v w : M) :
    originalTensorSquareMap (R := R) M (r ⊗ₜ[A] (v ⊗ₜ[A] w)) =
      fun i j => r * algebraMap A R (v.val i) * algebraMap A R (w.val j) := by
  ext i j
  simp only [originalTensorSquareMap, LinearMap.liftBaseChange_tmul,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, vecMulVecBilin]
  change (r • Matrix.vecMulVec (fun k => algebraMap A R (v.val k))
    (fun k => algebraMap A R (w.val k))) i j = _
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply]
  exact (mul_assoc _ _ _).symm

end TensorSquare
section TensorImage
variable {A F R : Type*} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing R] [IsDomain R] [Algebra A R] {n : ℕ}
  (L : BasedLattice A F n) (M : Submodule A (Fin n → A))

private theorem outer_mem_originalTensorSquare (x y : Fin n → R)
    (hx : x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) M))
    (hy : y ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) M)) :
    Matrix.vecMulVec x y ∈ LinearMap.range (originalTensorSquareMap (R := R) M) := by
  obtain ⟨tx, rfl⟩ := hx
  obtain ⟨ty, rfl⟩ := hy
  induction tx using TensorProduct.induction_on with
  | zero =>
    simpa only [map_zero, Matrix.zero_vecMulVec] using
      (LinearMap.range (originalTensorSquareMap (R := R) M)).zero_mem
  | tmul r v =>
    induction ty using TensorProduct.induction_on with
    | zero =>
      simpa only [map_zero, Matrix.vecMulVec_zero] using
        (LinearMap.range (originalTensorSquareMap (R := R) M)).zero_mem
    | tmul t w =>
      refine ⟨(r*t) ⊗ₜ[A] (v ⊗ₜ[A] w), ?_⟩
      ext i j
      simp only [originalTensorSquareMap_tmul, L.scalarSubmoduleMap_tmul,
        Matrix.vecMulVec_apply]
      ring
    | add a b ha hb =>
      simpa only [map_add, Matrix.vecMulVec_add] using
        (LinearMap.range (originalTensorSquareMap (R := R) M)).add_mem ha hb
  | add a b ha hb =>
    simpa only [map_add, Matrix.add_vecMulVec] using
      (LinearMap.range (originalTensorSquareMap (R := R) M)).add_mem ha hb

private theorem block_mem_originalTensorSquare {j k : ℕ}
    (X : Matrix (Fin n) (Fin j) R) (K : Matrix (Fin j) (Fin k) R)
    (Z : Matrix (Fin n) (Fin k) R)
    (hX : ∀ a, (fun i => X i a) ∈
      LinearMap.range (L.scalarSubmoduleMap (O := R) M))
    (hZ : ∀ b, (fun i => Z i b) ∈
      LinearMap.range (L.scalarSubmoduleMap (O := R) M)) :
    X*K*Z.transpose ∈ LinearMap.range (originalTensorSquareMap (R := R) M) := by
  have he : X*K*Z.transpose =
      ∑ a : Fin j, ∑ b : Fin k,
        K a b • Matrix.vecMulVec (fun i => X i a) (fun i => Z i b) := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Finset.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  exact (LinearMap.range (originalTensorSquareMap (R := R) M)).smul_mem (K a b)
    (L.outer_mem_originalTensorSquare M _ _ (hX a) (hZ b))

end TensorImage

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- The B_i tensor-square coefficient map, with R on the left. -/
def specialNormTensorSquareMap (i : ℕ) :
    Rₚ ⊗[A] ((L.normLattice D.uniformizer i) ⊗[A] (L.normLattice D.uniformizer i)) →ₗ[Rₚ]
      Matrix (Fin n) (Fin n) Rₚ :=
  originalTensorSquareMap (L.normLattice D.uniformizer i)

/-- All pure-tensor coefficients, not a transported surrogate tensor. -/
theorem specialNormTensorSquareMap_tmul (i : ℕ) (r : Rₚ)
    (v w : L.normLattice D.uniformizer i) :
    L.specialNormTensorSquareMap D m q i (r ⊗ₜ[A] (v ⊗ₜ[A] w)) =
      fun j k => r * algebraMap A Rₚ (v.val j) * algebraMap A Rₚ (w.val k) :=
  originalTensorSquareMap_tmul (L.normLattice D.uniformizer i) r v w

/-- Minimum Wall factor has an unsaturated tensor preimage
for its scaled logarithmic derivative before the Gram factor. -/
theorem specialWallMinimum_scaledLog_tensor
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    let u := B.point LR (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm).ne_zero
    let d := L.specialTangentDerivation D m q ell
    ∃ t : Rₚ ⊗[A] ((L.normLattice D.uniformizer B.scale) ⊗[A]
        (L.normLattice D.uniformizer B.scale)),
      (algebraMap A Rₚ D.uniformizer)^B.scale • (u.inverse * u.matrix.map d) =
        L.specialNormTensorSquareMap D m q B.scale t * LR.gram := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ := L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  let u := B.point LR (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm).ne_zero
  let d := L.specialTangentDerivation D m q ell
  let Z := LR.integralWallBlockZ gR B.W
  let K := B.E⁻¹
  let S := LinearMap.range (L.scalarSubmoduleMap (O := Rₚ)
    (L.normLattice D.uniformizer B.scale))
  let T := LinearMap.range (L.specialNormTensorSquareMap D m q B.scale)
  have hZ : ∀ a : Fin B.rank, (fun j => Z j a) ∈ S := fun a =>
    (L.specialWallMinimum_columns_normTensor D m hm q hq g hg a).1
  have hdZ : ∀ a : Fin B.rank, (fun j => Z.map d j a) ∈ S := fun a =>
    (L.specialWallMinimum_columns_normTensor D m hm q hq g hg a).2 ell
  let u0 := (L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ)).symm u
  have hi : ∀ x ∈ S, u.inverse *ᵥ x ∈ S := by
    intro x hx
    exact (L.specialPoint_normTensor_mem_iff D m hm q hq u0 B.scale x).2.mpr hx
  have hUZ : ∀ a : Fin B.rank, (fun j => (u.inverse*Z) j a) ∈ S :=
    fun a => hi _ (hZ a)
  have hUdZ : ∀ a : Fin B.rank, (fun j => (u.inverse*Z.map d) j a) ∈ S :=
    fun a => hi _ (hdZ a)
  have h1 : u.inverse*Z.map d*K*Z.transpose ∈ T :=
    L.block_mem_originalTensorSquare _ _ K Z hUdZ hZ
  have h2 : u.inverse*Z*K.map d*Z.transpose ∈ T :=
    L.block_mem_originalTensorSquare _ _ (K.map d) Z hUZ hZ
  have h3 : u.inverse*Z*K*(Z.map d).transpose ∈ T :=
    L.block_mem_originalTensorSquare _ _ K (Z.map d) hUZ hdZ
  obtain ⟨t, ht⟩ := T.neg_mem (T.add_mem (T.add_mem h1 h2) h3)
  refine ⟨t, ?_⟩
  rw [ht]
  exact L.specialWallMinimum_scaledLog D m hm q hq g hg ell

-- Skew tensor,zero diagonal,exterior/rho/J_L and both Lie inclusions remain open.
end LocalDensityMass.BasedLattice
