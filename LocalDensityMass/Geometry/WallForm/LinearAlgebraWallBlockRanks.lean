import LocalDensityMass.Geometry.WallForm.WallRankSplit
import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlock
import Mathlib.LinearAlgebra.Matrix.Rank

/-! TWO Wall block ranks. Image lifts/scaled full
coefficients construct the splitting and kernel factorization internally. -/
noncomputable section
namespace LocalDensityMass.WallBlockRanks
open Matrix
universe u
variable {K : Type u} [Field K] {n j : ℕ}

/-- Y factors through I-g, with full source inverse/Gram coordinates. -/
def coordinateFactor (H V : Matrix (Fin n) (Fin n) K) (a : K)
    (W : Matrix (Fin n) (Fin j) K) : Matrix (Fin j) (Fin n) K :=
  -(a⁻¹ • (W.transpose*H*V))

/-- Source scaled block equations give the splitting YW=E. -/
theorem split_equation (H G : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) : Y*W=E := by
  have hm : a • (Y*W)=a • E := by
    rw [← Matrix.smul_mul, ← hZY]
    exact hC
  ext r c
  exact mul_left_cancel₀ ha (congrArg (fun B : Matrix (Fin j) (Fin j) K => B r c) hm)

/-- Full Gram/inverse law gives the adjoint relation, no determinant replacement. -/
theorem adjoint (H G V : Matrix (Fin n) (Fin n) K)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) : G.transpose*H=H*V := by
  calc
    _ = (G.transpose*H)*(G*V) := by rw [hGV, Matrix.mul_one]
    _ = (G.transpose*H*G)*V := by simp only [Matrix.mul_assoc]
    _ = H*V := by rw [hg]

/-- Literal whole coordinate factorization Y=B(I-g), derived internally. -/
theorem factor_equation (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (Y : Matrix (Fin j) (Fin n) K)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    Y=coordinateFactor H V a W*(1-G) := by
  have hd : (1-G).transpose*H=-(H*V)*(1-G) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, adjoint H G V hg hGV]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, hVG, Matrix.mul_one]
    abel
  have hm : a • Y=-(W.transpose*H*V)*(1-G) := by
    rw [← hZY, Matrix.transpose_mul, Matrix.mul_assoc, hd]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  have he := congrArg (fun B => a⁻¹ • B) hm
  simpa only [coordinateFactor, smul_smul, inv_mul_cancel₀ ha, one_smul,
    Matrix.smul_mul, smul_neg, Matrix.neg_mul] using he

/-- Normalized image preimages split Y, with E's inverse. -/
theorem normalized_split (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det) (hs : Y*W=E) :
    Y*(W*E⁻¹)=1 := by
  rw [← Matrix.mul_assoc, hs, Matrix.mul_nonsing_inv E hE]

/-- Same kernel is annihilated by Y, from the coordinate factor. -/
theorem kernel_le (D : Matrix (Fin n) (Fin n) K) (B Y : Matrix (Fin j) (Fin n) K)
    (hf : Y=B*D) : LinearMap.ker D.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
  intro x hx
  change Y.mulVecLin x=0
  rw [hf, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [show D.mulVecLin x=0 from hx, map_zero]

/-- Entire matrix remainder kernel equivalence, with D/w/Y. -/
def matrixKernelEquiv (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hs : Y*w=1)
    (hk : LinearMap.ker D.mulVecLin ≤ LinearMap.ker Y.mulVecLin) :
    LinearMap.ker (WallRankSplit.remainder D.mulVecLin w.mulVecLin Y.mulVecLin) ≃ₗ[K]
      (LinearMap.ker D.mulVecLin × (Fin j → K)) :=
  WallRankSplit.kernelEquiv D.mulVecLin w.mulVecLin Y.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hs, Matrix.mulVecLin_one]) hk

/-- Exact rank of extracted matrix, using the constructed splitting. -/
theorem extracted_rank (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hs : Y*w=1)
    (hk : LinearMap.ker D.mulVecLin ≤ LinearMap.ker Y.mulVecLin) : (D*w*Y).rank=j := by
  have hr := WallRankSplit.extracted_finrank D.mulVecLin w.mulVecLin Y.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hs, Matrix.mulVecLin_one]) hk
  change Module.finrank K (LinearMap.range (D*w*Y).mulVecLin)=j
  have he : (D*w*Y).mulVecLin = WallRankSplit.extracted D.mulVecLin w.mulVecLin Y.mulVecLin := by
    simp only [Matrix.mulVecLin_mul, WallRankSplit.extracted]
  have hr' := (congrArg
    (fun f : (Fin n → K) →ₗ[K] (Fin n → K) => Module.finrank K (LinearMap.range f)) he).trans hr
  simpa only [Module.finrank_fin_fun] using hr'

/-- Exact matrix rank balance; natural subtraction is derived only afterward. -/
theorem remainder_rank_balance (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hs : Y*w=1)
    (hk : LinearMap.ker D.mulVecLin ≤ LinearMap.ker Y.mulVecLin) : (D-D*w*Y).rank+j=D.rank := by
  have he : (D-D*w*Y).mulVecLin=WallRankSplit.remainder D.mulVecLin w.mulVecLin Y.mulVecLin := by
    apply LinearMap.ext
    intro x
    change (D-D*w*Y)*ᵥ x=D*ᵥ x-D*ᵥ (w*ᵥ (Y*ᵥ x))
    simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hr := WallRankSplit.remainder_finrank_balance D.mulVecLin w.mulVecLin Y.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hs, Matrix.mulVecLin_one]) hk
  change Module.finrank K (LinearMap.range (D-D*w*Y).mulVecLin)+j=Module.finrank K (LinearMap.range D.mulVecLin)
  rw [he]
  simpa only [Module.finrank_fin_fun] using hr
/-- Whole image projection from the coordinate factor. -/
def projection (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (B : Matrix (Fin j) (Fin n) K) : Matrix (Fin n) (Fin n) K := D*w*B

/-- Whole projection square PD=DwY follows from coordinate factorization. -/
theorem projection_image (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (B Y : Matrix (Fin j) (Fin n) K) (hf : Y=B*D) : projection D w B*D=D*w*Y := by
  dsimp [projection]
  rw [Matrix.mul_assoc, ← hf]

/-- Genuine whole projection idempotence, not an assumed projection certificate. -/
theorem projection_idempotent (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (B Y : Matrix (Fin j) (Fin n) K) (hf : Y=B*D) (hs : Y*w=1) :
    projection D w B*projection D w B=projection D w B := by
  have hb : B*D*w=1 := by rw [← hf, hs]
  calc
    _ = D*w*(B*D*w)*B := by simp only [projection, Matrix.mul_assoc]
    _ = projection D w B := by rw [hb, Matrix.mul_one]; rfl

/-- Projection fixes the entire extracted image, retaining every coordinate. -/
theorem projection_fixes_image (D : Matrix (Fin n) (Fin n) K) (w : Matrix (Fin n) (Fin j) K)
    (B Y : Matrix (Fin j) (Fin n) K) (hf : Y=B*D) (hs : Y*w=1) :
    projection D w B*(D*w)=D*w := by
  rw [← Matrix.mul_assoc, projection_image D w B Y hf, Matrix.mul_assoc, hs, Matrix.mul_one]

/-- TWO full source block hypotheses construct every rank-splitting premise. -/
theorem field_splitting (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    Y*(W*E⁻¹)=1 ∧ LinearMap.ker (1-G).mulVecLin ≤ LinearMap.ker Y.mulVecLin :=
  ⟨normalized_split W E Y hE (split_equation H G a ha W E Y hC hZY),
    kernel_le (1-G) (coordinateFactor H V a W) Y (factor_equation H G V a ha W Y hg hGV hVG hZY)⟩

/-- First source eq3g rank, on the whole block factor. -/
theorem field_factor_rank (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    (1-WallBlock.factor ((1-G)*W) E Y).rank=j := by
  have hs := field_splitting H G V a ha W E Y hE hg hGV hVG hC hZY
  have he : 1-WallBlock.factor ((1-G)*W) E Y=(1-G)*(W*E⁻¹)*Y := by
    dsimp [WallBlock.factor]
    rw [← Matrix.mul_assoc]
    abel
  rw [he]
  exact extracted_rank (1-G) (W*E⁻¹) Y hs.1 hs.2

/-- Source remaining image has exact additive balance before correcting by u inverse. -/
theorem field_difference_rank_balance (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    (WallBlock.factor ((1-G)*W) E Y-G).rank+j=(1-G).rank := by
  have hs := field_splitting H G V a ha W E Y hE hg hGV hVG hC hZY
  have he : WallBlock.factor ((1-G)*W) E Y-G=(1-G)-(1-G)*(W*E⁻¹)*Y := by
    dsimp [WallBlock.factor]
    rw [← Matrix.mul_assoc]
    abel
  rw [he]
  exact remainder_rank_balance (1-G) (W*E⁻¹) Y hs.1 hs.2

/-- Both already proved inverse laws construct the inverse-factor unit. -/
def inverseUnit (Z : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det) (hYZ : Y*Z=E+E.transpose) :
    (Matrix (Fin n) (Fin n) K)ˣ where
  val := WallBlock.inverse Z E Y
  inv := WallBlock.factor Z E Y
  val_inv := WallBlock.inverse_mul_factor Z E Y hE hYZ
  inv_val := WallBlock.factor_mul_inverse Z E Y hE hYZ

/-- Literal corrected image identity I-u inverse*g=u inverse*(u-g). -/
theorem corrected_matrix (Z : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (G : Matrix (Fin n) (Fin n) K)
    (hE : IsUnit E.det) (hYZ : Y*Z=E+E.transpose) :
    1-WallBlock.inverse Z E Y*G=WallBlock.inverse Z E Y*(WallBlock.factor Z E Y-G) := by
  rw [Matrix.mul_sub, WallBlock.inverse_mul_factor Z E Y hE hYZ]

/-- Source corrected-rank balance, with inverse/Gram/splitting all constructed. -/
theorem field_corrected_rank_balance (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hH : H.IsSymm) (hE : IsUnit E.det)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    (1-WallBlock.inverse ((1-G)*W) E Y*G).rank+j=(1-G).rank := by
  have hYZ := WallBlock.normalized_equation H G a ha W E Y hH hg hC hZY
  have hu : IsUnit (WallBlock.inverse ((1-G)*W) E Y) := ⟨inverseUnit ((1-G)*W) E Y hE hYZ, rfl⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [corrected_matrix _ E Y G hE hYZ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd]
  exact field_difference_rank_balance H G V a ha W E Y hE hg hGV hVG hC hZY

/-- Second source eq3g rank, with nontruncated subtraction supplied by balance. -/
theorem field_corrected_rank (H G V : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hH : H.IsSymm) (hE : IsUnit E.det)
    (hg : G.transpose*H*G=H) (hGV : G*V=1) (hVG : V*G=1)
    (hC : WallBlock.coefficients H ((1-G)*W) W=a • E)
    (hZY : ((1-G)*W).transpose*H=a • Y) :
    (1-WallBlock.inverse ((1-G)*W) E Y*G).rank=(1-G).rank-j := by
  have hb := field_corrected_rank_balance H G V a ha W E Y hH hE hg hGV hVG hC hZY
  omega
end LocalDensityMass.WallBlockRanks
