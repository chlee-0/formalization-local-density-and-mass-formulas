import LocalDensityMass.Foundations.LatticeTheory.StrictNormImage

/-! Normalize a modular block by its scale, retaining integral Gram,
h and the canonical quadratic quotient. No classification is used. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}
namespace ScaledUnimodularGram
variable {π : A} {s : ℕ} (P : L.ScaledUnimodularGram π s) (hπ : π ≠ 0)

/-- The integral Gram of the normalized modular block. -/
def normalizedLattice : BasedLattice A F n where
  rank_pos := L.rank_pos
  gram := P.primitive
  gram_symmetric := by
    ext j k
    apply mul_left_cancel₀ (pow_ne_zero s hπ)
    have hf := P.factorization
    have h1 := congrFun (congrFun hf k) j
    have h2 := congrFun (congrFun hf j) k
    change L.gram k j = π^s*P.primitive k j at h1
    change L.gram j k = π^s*P.primitive j k at h2
    exact h1.symm.trans ((L.gram_symmetric.apply j k).trans h2)
  generic_det_ne_zero := by
    have hd := congrArg Matrix.det P.inverse_mul
    rw [Matrix.det_mul,Matrix.det_one] at hd
    have hu : P.primitive.det ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hd
      exact zero_ne_one hd
    change ((algebraMap A F).mapMatrix P.primitive).det ≠ 0
    rw [← RingHom.map_det]
    exact fun hz => hu ((IsFractionRing.injective A F) (by simpa only [map_zero] using hz))

/-- The primitive inverse proves unimodularity. It is already derived from P. -/
def normalizedPresentation : (P.normalizedLattice hπ).ScaledUnimodularGram π 0 where
  primitive := P.primitive
  inverse := P.inverse
  factorization := by
    change P.primitive = π^0 • P.primitive
    rw [pow_zero,one_smul]
  inverse_mul := P.inverse_mul

theorem normalized_modular : (P.normalizedLattice hπ).IsModular π 0 :=
  (P.normalizedPresentation hπ).isModular hπ

theorem normalized_pairing (x y : Fin n → A) :
    L.h x y = π^s * (P.normalizedLattice hπ).h x y := by
  rw [h,P.factorization,map_smul]
  rfl

theorem normalized_norm (x : Fin n → A) :
    L.Q x = π^s * (P.normalizedLattice hπ).Q x :=
  P.normalized_pairing hπ x x

/-- The normalization preserves the full shifted pairing filtration. -/
theorem normalized_pairingLattice (k : ℕ) :
    L.pairingLattice π (s+k) = (P.normalizedLattice hπ).pairingLattice π k := by
  ext x
  change (∀ y, π^(s+k) ∣ L.h x y) ↔ _
  constructor
  · intro hx y
    have hy := hx y
    rw [P.normalized_pairing hπ,pow_add] at hy
    exact (mul_dvd_mul_iff_left (pow_ne_zero s hπ)).mp hy
  · intro hx y
    rw [P.normalized_pairing hπ,pow_add]
    exact mul_dvd_mul_left (π^s) (hx y)

/-- B_(s+k) equals the normalized block's B_k, on integral coordinates. -/
theorem normalized_normLattice (k : ℕ) :
    L.normLattice π (s+k) = (P.normalizedLattice hπ).normLattice π k := by
  ext x
  change (x ∈ L.pairingLattice π (s+k) ∧ (2*π^(s+k)) ∣ L.Q x) ↔ _
  rw [P.normalized_pairingLattice hπ,P.normalized_norm hπ,pow_add]
  have he : 2*(π^s*π^k) = π^s*(2*π^k) := by ring
  rw [he,mul_dvd_mul_iff_left (pow_ne_zero s hπ)]
  rfl

/-- Identity integral coordinates, with membership transport. -/
def normalizedNormEquiv (k : ℕ) :
    L.normLattice π (s+k) ≃ₗ[A] (P.normalizedLattice hπ).normLattice π k where
  toFun x := ⟨x.val,(P.normalized_normLattice hπ k).le x.property⟩
  invFun x := ⟨x.val,(P.normalized_normLattice hπ k).ge x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem normalizedNormEquiv_coe (k : ℕ) (x : L.normLattice π (s+k)) :
    (P.normalizedNormEquiv hπ k x : Fin n → A) = x := rfl

/-- Ideal covariance for the form, on every integral submodule. -/
theorem normalized_scaleIdeal (S : Submodule A (Fin n → A)) :
    L.scaleIdeal S = Ideal.span {π^s}*(P.normalizedLattice hπ).scaleIdeal S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_,(P.normalizedLattice hπ).pairing_mem_scaleIdeal S x y,(P.normalized_pairing hπ x y).symm⟩
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hc
      exact P.normalized_pairing hπ x y ▸ L.pairing_mem_scaleIdeal S x y
    | zero => simp
    | add x y hx hy ix iy => simpa [mul_add] using (L.scaleIdeal S).add_mem ix iy
    | smul t x hx ix => simpa [smul_eq_mul,mul_left_comm] using (L.scaleIdeal S).mul_mem_left t ix

theorem normalized_normIdeal (S : Submodule A (Fin n → A)) :
    L.normIdeal S = Ideal.span {π^s}*(P.normalizedLattice hπ).normIdeal S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_,(P.normalizedLattice hπ).norm_mem_normIdeal S x,(P.normalized_norm hπ x).symm⟩
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x,rfl⟩ := hc
      exact P.normalized_norm hπ x ▸ L.norm_mem_normIdeal S x
    | zero => simp
    | add x y hx hy ix iy => simpa [mul_add] using (L.normIdeal S).add_mem ix iy
    | smul t x hx ix => simpa [smul_eq_mul,mul_left_comm] using (L.normIdeal S).mul_mem_left t ix

/-- Norm-group covariance retains represented Q and the 2 scale term. -/
theorem normalized_normGroup (S : Submodule A (Fin n → A)) (z : A) :
    z ∈ L.normGroup S ↔ ∃ w ∈ (P.normalizedLattice hπ).normGroup S, π^s*w=z := by
  constructor
  · rintro ⟨x,c,hc,rfl⟩
    rw [P.normalized_scaleIdeal hπ S] at hc
    obtain ⟨d,hd,he⟩ := Ideal.mem_span_singleton_mul.mp hc
    refine ⟨(P.normalizedLattice hπ).Q x+2*d,⟨x,d,hd,rfl⟩,?_⟩
    rw [P.normalized_norm hπ,← he]
    ring
  · rintro ⟨w,⟨x,d,hd,rfl⟩,rfl⟩
    refine ⟨x,π^s*d,?_,?_⟩
    · rw [P.normalized_scaleIdeal hπ S]
      exact Ideal.mem_span_singleton_mul.mpr ⟨d,hd,rfl⟩
    · rw [P.normalized_norm hπ]
      ring

theorem normalized_normGroupCore (S : Submodule A (Fin n → A)) :
    L.normGroupCore S = Ideal.span {π^s}*(P.normalizedLattice hπ).normGroupCore S := by
  apply le_antisymm
  · intro c hc
    obtain ⟨z,hz,he⟩ := (P.normalized_normGroup hπ S c).mp (L.normGroupCore_le_normGroup S hc)
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨z,?_,he⟩
    intro t
    obtain ⟨w,hw,hwc⟩ := (P.normalized_normGroup hπ S (t*c)).mp (hc t)
    have hwz : w = t*z := mul_left_cancel₀ (pow_ne_zero s hπ) (by rw [hwc,← he]; ring)
    simpa only [hwz] using hw
  · intro c hc t
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hc
    exact (P.normalized_normGroup hπ S _).mpr ⟨t*z,hz t,by ring⟩

theorem normalized_weightIdeal (S : Submodule A (Fin n → A)) :
    L.weightIdeal S π = Ideal.span {π^s}*(P.normalizedLattice hπ).weightIdeal S π := by
  simp only [weightIdeal,P.normalized_scaleIdeal hπ,P.normalized_normGroupCore hπ,Ideal.mul_sup]
  congr 1 <;> ac_rfl

/-- The determinant shift retains the rank, not the largest Jordan scale alone. -/
theorem normalized_det :
    L.gram.det = π^(s*n)*(P.normalizedLattice hπ).gram.det := by
  change L.gram.det = π^(s*n)*P.primitive.det
  rw [P.factorization,Matrix.det_smul,Fintype.card_fin,pow_mul]

variable [CharZero A]

/-- Q/(2*pi^(s+k)) is exactly the primitive Q/(2*pi^k), integrally. -/
theorem normalized_integralQValue (k : ℕ) (x : L.normLattice π (s+k)) :
    L.integralQValue π (s+k) x =
      (P.normalizedLattice hπ).integralQValue π k (P.normalizedNormEquiv hπ k x) := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
    (pow_ne_zero (s+k) hπ))
  calc
    (2*π^(s+k))*L.integralQValue π (s+k) x = L.Q x := L.integralQValue_spec π (s+k) x
    _ = π^s*(P.normalizedLattice hπ).Q (P.normalizedNormEquiv hπ k x) :=
      P.normalized_norm hπ x
    _ = π^s*((2*π^k)*(P.normalizedLattice hπ).integralQValue π k
        (P.normalizedNormEquiv hπ k x)) :=
      congrArg (π^s * ·) ((P.normalizedLattice hπ).integralQValue_spec π k
        (P.normalizedNormEquiv hπ k x)).symm
    _ = (2*π^(s+k))*(P.normalizedLattice hπ).integralQValue π k
        (P.normalizedNormEquiv hπ k x) := by rw [pow_add]; ring

variable {κ : Type*} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)
variable (P : L.ScaledUnimodularGram D.uniformizer s)

/-- The reduced quadratic is preserved before taking any quotient. -/
theorem normalized_reducedQuadratic (k : ℕ) (x : L.normLattice D.uniformizer (s+k)) :
    L.reducedIntegralQuadratic D (s+k) x =
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).reducedIntegralQuadratic D k
        (P.normalizedNormEquiv D.uniformizer_irreducible.ne_zero k x) := by
  exact congrArg D.reduction (P.normalized_integralQValue D.uniformizer_irreducible.ne_zero k x)

/-- Simultaneous quadratic/polar radicals transport. No polar nondegeneracy premise. -/
theorem normalized_quadraticKernel (k : ℕ) :
    (L.quadraticKernel D (s+k)).map
      (P.normalizedNormEquiv D.uniformizer_irreducible.ne_zero k).toLinearMap =
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).quadraticKernel D k := by
  let e := P.normalizedNormEquiv D.uniformizer_irreducible.ne_zero k
  let M := P.normalizedLattice D.uniformizer_irreducible.ne_zero
  have hp : ∀ x y, QuadraticMap.polar (L.reducedIntegralQuadratic D (s+k)) x y =
      QuadraticMap.polar (M.reducedIntegralQuadratic D k) (e x) (e y) := by
    intro x y
    change L.reducedIntegralQuadratic D (s+k) (x+y) -
      L.reducedIntegralQuadratic D (s+k) x - L.reducedIntegralQuadratic D (s+k) y =
      M.reducedIntegralQuadratic D k (e x+e y) - M.reducedIntegralQuadratic D k (e x) -
        M.reducedIntegralQuadratic D k (e y)
    rw [← e.map_add]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (P.normalized_reducedQuadratic D k (x+y))
        (P.normalized_reducedQuadratic D k x)) (P.normalized_reducedQuadratic D k y)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · exact (P.normalized_reducedQuadratic D k x).symm.trans hx.1
    · intro y
      obtain ⟨w,rfl⟩ := e.surjective y
      exact (hp x w).symm.trans (hx.2 w)
  · intro hz
    refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
    refine ⟨?_,?_⟩
    · have hz0 : M.reducedIntegralQuadratic D k (e (e.symm z)) = 0 := by
        rw [e.apply_symm_apply]
        exact hz.1
      exact (P.normalized_reducedQuadratic D k (e.symm z)).trans hz0
    · intro y
      rw [hp,e.apply_symm_apply]
      exact hz.2 (e y)

/-- Integral quotient transport induced by identity coordinates. -/
def normalizedResidualEquivA (k : ℕ) :
    L.Residual D (s+k) ≃ₗ[A]
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).Residual D k :=
  Submodule.Quotient.equiv _ _ (P.normalizedNormEquiv D.uniformizer_irreducible.ne_zero k)
    (P.normalized_quadraticKernel D k)

/-- Residue scalars upgrade the same map to a k-linear equivalence. -/
def normalizedResidualEquiv (k : ℕ) :
    letI := L.residualModule D (s+k)
    letI := (P.normalizedLattice D.uniformizer_irreducible.ne_zero).residualModule D k
    L.Residual D (s+k) ≃ₗ[κ]
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).Residual D k := by
  let M := P.normalizedLattice D.uniformizer_irreducible.ne_zero
  let e := P.normalizedResidualEquivA D k
  let f := ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.quadraticKernel D (s+k))
      (fun x => L.piMultiple_le_quadraticKernel D (s+k) (L.pi_smul_mem D (s+k) x)))
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (M.quadraticKernel D k)
      (fun x => M.piMultiple_le_quadraticKernel D k (M.pi_smul_mem D k x))) e.toLinearMap
  exact LinearEquiv.ofBijective f e.bijective

@[simp] theorem normalizedResidualEquiv_mk (k : ℕ) (x : L.normLattice D.uniformizer (s+k)) :
    P.normalizedResidualEquiv D k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.normalizedNormEquiv D.uniformizer_irreducible.ne_zero k x) := rfl

theorem normalizedResidualEquiv_quadratic (k : ℕ) (z : L.Residual D (s+k)) :
    (P.normalizedLattice D.uniformizer_irreducible.ne_zero).residualQuadratic D k
      (P.normalizedResidualEquiv D k z) = L.residualQuadratic D (s+k) z := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D (s+k)) z
  rw [P.normalizedResidualEquiv_mk]
  exact (P.normalized_reducedQuadratic D k x).symm

theorem normalized_residualDimension (k : ℕ) :
    L.residualDimension D (s+k) =
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).residualDimension D k := by
  letI := L.residualModule D (s+k)
  letI := (P.normalizedLattice D.uniformizer_irreducible.ne_zero).residualModule D k
  exact (P.normalizedResidualEquiv D k).finrank_eq

/-- Both extended ideal exponents retain the scale shift. -/
theorem normalized_normExponent (S : Submodule A (Fin n → A)) :
    L.normExponent S D.uniformizer D.uniformizer_irreducible = (s : ℕ∞)+
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).normExponent S
        D.uniformizer D.uniformizer_irreducible := by
  rw [normExponent,P.normalized_normIdeal D.uniformizer_irreducible.ne_zero,
    DVR.idealExponent_mul,DVR.idealExponent_span_pow]
  rfl

theorem normalized_weightExponent (S : Submodule A (Fin n → A)) :
    L.weightExponent S D.uniformizer D.uniformizer_irreducible = (s : ℕ∞)+
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).weightExponent S
        D.uniformizer D.uniformizer_irreducible := by
  rw [weightExponent,P.normalized_weightIdeal D.uniformizer_irreducible.ne_zero,
    DVR.idealExponent_mul,DVR.idealExponent_span_pow]
  rfl

/-- Even rank makes the signed determinant normalization a nonzero square. -/
theorem normalized_signedDet_square (hn : Even n) :
    ∃ y : F, y ≠ 0 ∧
      (-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det =
        ((-1 : F)^(n/2)*((P.normalizedLattice D.uniformizer_irreducible.ne_zero).gram.map
          (algebraMap A F)).det)*y^2 := by
  obtain ⟨k,hk⟩ := hn
  have hp : algebraMap A F D.uniformizer ≠ 0 :=
    by simpa only [map_zero] using
      (IsFractionRing.injective A F).ne D.uniformizer_irreducible.ne_zero
  refine ⟨(algebraMap A F D.uniformizer)^(s*k),pow_ne_zero _ hp,?_⟩
  change (-1 : F)^(n/2)*((algebraMap A F).mapMatrix L.gram).det =
    (-1 : F)^(n/2)*((algebraMap A F).mapMatrix
      (P.normalizedLattice D.uniformizer_irreducible.ne_zero).gram).det *
        ((algebraMap A F) D.uniformizer ^ (s*k))^2
  rw [← RingHom.map_det,← RingHom.map_det,P.normalized_det D.uniformizer_irreducible.ne_zero,
    map_mul,map_pow]
  have he : s*n=(s*k)*2 := by rw [hk]; ring
  rw [he,pow_mul]
  ring

/-- Determinant square defects keep infinity through normalization. -/
theorem normalized_signedDet_defect (hn : Even n) :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^(n/2)*((P.normalizedLattice D.uniformizer_irreducible.ne_zero).gram.map
        (algebraMap A F)).det) := by
  obtain ⟨y,hy,he⟩ := P.normalized_signedDet_square D hn
  rw [he]
  exact QuadraticDefect.exponent_square_mul D.uniformizer D.uniformizer_irreducible _ y hy

end ScaledUnimodularGram

namespace JordanAssembly
variable {π : A} (J : L.JordanAssembly π) (hπ : π ≠ 0)

/-- The normalized source constituent; its presentation comes from the dual. -/
def normalizedBlock (j : J.index) : BasedLattice A F (J.rank j) :=
  ((J.modular j).presentation hπ).normalizedLattice hπ

theorem normalizedBlock_modular (j : J.index) :
    (J.normalizedBlock hπ j).IsModular π 0 :=
  ((J.modular j).presentation hπ).normalized_modular hπ

theorem normalizedBlock_pairing (j : J.index) (x y : Fin (J.rank j) → A) :
    L.h (J.decomposition.embedding j x) (J.decomposition.embedding j y) =
      π^(J.scale j)*(J.normalizedBlock hπ j).h x y := by
  rw [J.decomposition.restriction_pairing]
  exact ((J.modular j).presentation hπ).normalized_pairing hπ x y

theorem normalizedBlock_norm (j : J.index) (x : Fin (J.rank j) → A) :
    L.Q (J.decomposition.embedding j x) =
      π^(J.scale j)*(J.normalizedBlock hπ j).Q x :=
  J.normalizedBlock_pairing hπ j x x

variable [CharZero A] {κ : Type*} [IsDiscreteValuationRing A]
    [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
    (J : L.JordanAssembly D.uniformizer)

/-- This compares the selected block's residual space, not the ambient residual space. -/
def normalizedBlockResidualEquiv (j : J.index) (k : ℕ) :
    letI := (J.decomposition.block j).residualModule D (J.scale j+k)
    letI := (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualModule D k
    (J.decomposition.block j).Residual D (J.scale j+k) ≃ₗ[κ]
      (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).Residual D k :=
  ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalizedResidualEquiv D k

theorem normalizedBlockResidualEquiv_quadratic (j : J.index) (k : ℕ)
    (z : (J.decomposition.block j).Residual D (J.scale j+k)) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualQuadratic D k
      (J.normalizedBlockResidualEquiv D j k z) =
    (J.decomposition.block j).residualQuadratic D (J.scale j+k) z :=
  ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalizedResidualEquiv_quadratic D k z

end JordanAssembly
end LocalDensityMass.BasedLattice
