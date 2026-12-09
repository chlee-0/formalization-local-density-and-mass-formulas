import LocalDensityMass.Foundations.AffineGeometry.Points.GenericNormPoint
import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalLieImage

/-! Conjugation step of the physical rho(JL) argument.
The Point Gram/inverse laws and outer-product APIs
supply the private matrix comparison. -/
noncomputable section
open scoped Matrix TensorProduct
namespace LocalDensityMass.BasedLattice
section OriginalMatrixIdentity
variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {n : ℕ}

private theorem point_gram_right (H : Matrix (Fin n) (Fin n) A)
    (g : NaiveOrthogonal.Point H K) :
    H.map (algebraMap A K)*g.matrix = g.inverse.transpose*H.map (algebraMap A K) := by
  have hi : g.inverse.transpose*g.matrix.transpose = 1 := by
    rw [← Matrix.transpose_mul,g.mul_inverse,Matrix.transpose_one]
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => g.inverse.transpose*M)
    g.gram_eq
  simpa only [← Matrix.mul_assoc,hi,Matrix.one_mul] using he

private theorem point_conjugate_skew_outer (H : Matrix (Fin n) (Fin n) A)
    (g : NaiveOrthogonal.Point H K) (v w : Fin n → K) :
    g.inverse*((Matrix.vecMulVec v w-Matrix.vecMulVec w v)*
        H.map (algebraMap A K))*g.matrix =
      (Matrix.vecMulVec (g.inverse*ᵥv) (g.inverse*ᵥw)-
        Matrix.vecMulVec (g.inverse*ᵥw) (g.inverse*ᵥv))*H.map (algebraMap A K) := by
  calc
    _ = (g.inverse*(Matrix.vecMulVec v w-Matrix.vecMulVec w v))*
        (H.map (algebraMap A K)*g.matrix) := by simp only [Matrix.mul_assoc]
    _ = (Matrix.vecMulVec (g.inverse*ᵥv) w-Matrix.vecMulVec (g.inverse*ᵥw) v)*
        (H.map (algebraMap A K)*g.matrix) := by
      rw [Matrix.mul_sub,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
    _ = (Matrix.vecMulVec (g.inverse*ᵥv) w-Matrix.vecMulVec (g.inverse*ᵥw) v)*
        (g.inverse.transpose*H.map (algebraMap A K)) := by
      rw [point_gram_right]
    _ = ((Matrix.vecMulVec (g.inverse*ᵥv) w-Matrix.vecMulVec (g.inverse*ᵥw) v)*
        g.inverse.transpose)*H.map (algebraMap A K) :=
      (Matrix.mul_assoc _ _ _).symm
    _ = _ := by
      rw [Matrix.sub_mul,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,
        Matrix.vecMul_transpose,Matrix.vecMul_transpose]
end OriginalMatrixIdentity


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

/-- Both norm-image vectors give a physical tensor witness.
The hypotheses specify the vectors being combined, not a caller tensor certificate. -/
theorem specialNormImages_scaledSkew_mem_physicalLieTensorRange (i : ℕ)
    (x y : Fin n → Rₚ)
    (hx : x ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)))
    (hy : y ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i))) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    ((algebraMap A (FractionRing Rₚ) D.uniformizer)⁻¹^i) •
      ((Matrix.vecMulVec (fun j => algebraMap Rₚ (FractionRing Rₚ) (x j))
          (fun j => algebraMap Rₚ (FractionRing Rₚ) (y j))-
        Matrix.vecMulVec (fun j => algebraMap Rₚ (FractionRing Rₚ) (y j))
          (fun j => algebraMap Rₚ (FractionRing Rₚ) (x j))) *
        L.gram.map (algebraMap A (FractionRing Rₚ))) ∈
      LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  let K := FractionRing Rₚ
  let f := algebraMap Rₚ K
  let H := L.gram.map (algebraMap A K)
  let p := algebraMap A K D.uniformizer
  let N := L.normLattice D.uniformizer i
  let S := L.scalarSubmoduleMap (O := Rₚ) N
  let Φ := L.specialPhysicalLieTensorMap D m hm q hq
  let I := LinearMap.range Φ
  let cv : (Fin n → Rₚ) →ₗ[Rₚ] (Fin n → K) := LinearMap.pi fun j =>
    (Algebra.linearMap Rₚ K).comp (LinearMap.proj j)
  let post : Matrix (Fin n) (Fin n) K →ₗ[Rₚ] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M => p⁻¹^i • (M*H)
      map_add' := by intro M T; rw [Matrix.add_mul,smul_add]
      map_smul' := by intro r M; rw [Matrix.smul_mul]; exact smul_comm _ _ _ }
  let skew : (Fin n → K) →ₗ[Rₚ] (Fin n → K) →ₗ[Rₚ]
      Matrix (Fin n) (Fin n) K :=
    vecMulVecBilin Rₚ Rₚ - (vecMulVecBilin Rₚ Rₚ).flip
  let β : (Fin n → Rₚ) →ₗ[Rₚ] (Fin n → Rₚ) →ₗ[Rₚ]
      Matrix (Fin n) (Fin n) K :=
    (skew.compl₁₂ cv cv).compr₂ post
  change β x y ∈ I
  obtain ⟨tx,rfl⟩ := hx
  obtain ⟨ty,rfl⟩ := hy
  induction tx using TensorProduct.induction_on with
  | zero =>
    simpa only [map_zero,LinearMap.zero_apply] using I.zero_mem
  | tmul r v =>
    induction ty using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using I.zero_mem
    | tmul t w =>
      let z : L.integralExteriorLieImage D :=
        ⟨((algebraMap A F D.uniformizer)⁻¹^i) •
          ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
              (fun j => algebraMap A F (w.val j))-
            Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
              (fun j => algebraMap A F (v.val j))) * L.gram.map (algebraMap A F)),
          L.scaledWedge_matrix_mem_integralExteriorLieImage D i v w⟩
      have hf (a : A) : f (algebraMap A Rₚ a) = algebraMap A K a :=
        (IsScalarTower.algebraMap_apply A Rₚ K a).symm
      have hcv (v : N) : cv (S ((1:Rₚ) ⊗ₜ[A] v)) =
          (fun j => algebraMap A K (v.val j)) := by
        ext j
        change f ((L.scalarSubmoduleMap (O := Rₚ) N) ((1:Rₚ) ⊗ₜ[A] v) j) = _
        rw [L.scalarSubmoduleMap_tmul]
        simp only [mul_one,hf]
      have h1 : β (S ((1:Rₚ) ⊗ₜ[A] v)) (S ((1:Rₚ) ⊗ₜ[A] w)) =
          Φ ((1:Rₚ) ⊗ₜ[A] z) := by
        rw [L.specialPhysicalLieTensorMap_scaledWedge]
        change post (skew (cv (S ((1:Rₚ) ⊗ₜ[A] v)))
          (cv (S ((1:Rₚ) ⊗ₜ[A] w)))) = _
        rw [hcv v,hcv w]
        rfl
      have hr (a : Rₚ) (v : N) : S (a ⊗ₜ[A] v) = a • S ((1:Rₚ) ⊗ₜ[A] v) := by
        rw [← map_smul]
        congr 1
        simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      refine ⟨(r*t) ⊗ₜ[A] z,?_⟩
      change Φ ((r*t) ⊗ₜ[A] z) = β (S (r ⊗ₜ[A] v)) (S (t ⊗ₜ[A] w))
      rw [hr r v,hr t w]
      rw [map_smul β r (S ((1:Rₚ) ⊗ₜ[A] v)),LinearMap.smul_apply]
      rw [map_smul (β (S ((1:Rₚ) ⊗ₜ[A] v))) t (S ((1:Rₚ) ⊗ₜ[A] w)),h1,smul_smul]
      have ht : (r*t) ⊗ₜ[A] z = (r*t) • ((1:Rₚ) ⊗ₜ[A] z) := by
        simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [ht,map_smul]
    | add a b ha hb =>
      simpa only [map_add] using I.add_mem ha hb
  | add a b ha hb =>
    simpa only [map_add,LinearMap.add_apply] using I.add_mem ha hb

/-- Every normalized generator has a physical tensor preimage after
conjugation by every OG(R) point. Both norm images are derived. -/
theorem specialPoint_conjugate_scaledWedge_mem_physicalLieTensorRange
    (g : NaiveOrthogonal.Point L.gram Rₚ) (i : ℕ)
    (v w : L.normLattice D.uniformizer i) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    let gK := NaiveOrthogonal.Point.map L.gram
      (IsScalarTower.toAlgHom A Rₚ (FractionRing Rₚ)) g
    let H := L.gram.map (algebraMap A (FractionRing Rₚ))
    gK.inverse *
      (((algebraMap A (FractionRing Rₚ) D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A (FractionRing Rₚ) (v.val j))
            (fun j => algebraMap A (FractionRing Rₚ) (w.val j))-
          Matrix.vecMulVec (fun j => algebraMap A (FractionRing Rₚ) (w.val j))
            (fun j => algebraMap A (FractionRing Rₚ) (v.val j)))*H)) * gK.matrix ∈
      LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  let K := FractionRing Rₚ
  let f := algebraMap Rₚ K
  let gK := NaiveOrthogonal.Point.map L.gram (IsScalarTower.toAlgHom A Rₚ K) g
  let vR : Fin n → Rₚ := fun j => algebraMap A Rₚ (v.val j)
  let wR : Fin n → Rₚ := fun j => algebraMap A Rₚ (w.val j)
  have hv : vR ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)) := by
    refine ⟨(1:Rₚ) ⊗ₜ[A] v,?_⟩
    simpa only [L.scalarSubmoduleMap_tmul,mul_one,vR]
  have hw : wR ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)) := by
    refine ⟨(1:Rₚ) ⊗ₜ[A] w,?_⟩
    simpa only [L.scalarSubmoduleMap_tmul,mul_one,wR]
  have hv' := (L.specialPoint_normTensor_mem_iff D m hm q hq g i vR).2.mpr hv
  have hw' := (L.specialPoint_normTensor_mem_iff D m hm q hq g i wR).2.mpr hw
  have he := L.specialNormImages_scaledSkew_mem_physicalLieTensorRange
    D m hm q hq i (g.inverse*ᵥvR) (g.inverse*ᵥwR) hv' hw'
  have hf (a : A) : f (algebraMap A Rₚ a) = algebraMap A K a :=
    (IsScalarTower.algebraMap_apply A Rₚ K a).symm
  have hvec (v : L.normLattice D.uniformizer i) :
      (fun j => f ((g.inverse*ᵥ(fun l => algebraMap A Rₚ (v.val l))) j)) =
        gK.inverse*ᵥ(fun l => algebraMap A K (v.val l)) := by
    ext j
    change f (∑ l, g.inverse j l * algebraMap A Rₚ (v.val l)) =
      ∑ l, f (g.inverse j l)*algebraMap A K (v.val l)
    simp only [map_sum,map_mul,hf]
  rw [hvec v,hvec w] at he
  convert he using 1
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) K =>
    (algebraMap A K D.uniformizer)⁻¹^i • M)
      (point_conjugate_skew_outer L.gram gK _ _)

end LocalDensityMass.BasedLattice
