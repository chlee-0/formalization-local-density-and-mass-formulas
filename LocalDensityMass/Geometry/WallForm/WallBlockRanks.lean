import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlockRanks
import LocalDensityMass.Geometry.WallForm.WallBlock

/-! Both lem3b ranks on same F/g/W/C/E/Z/Y and constructed
integral block point. Entire scalar/maps from SourceWallBlock retained.
No splitting, kernel, rank or projection certificate is supplied. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {n j : ℕ}
variable (L : BasedLattice A F n) (π : A) (s : ℕ) (hπ : π ≠ 0)
variable (g : NaiveOrthogonal.Point L.gram A) (W : Matrix (Fin n) (Fin j) A)
  (E : Matrix (Fin j) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
variable (hE : IsUnit E.det)
  (hC : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=π^s • E)
  (hZY : ((1-g.matrix)*W).transpose*L.gram=π^s • Y)

/-- Same full image matrix after faithful field scalars. -/
theorem integralWallBlockZ_fraction :
    (L.integralWallBlockZ g W).map (algebraMap A F)=
      (1-g.matrix.map (algebraMap A F))*W.map (algebraMap A F) := by
  simp only [integralWallBlockZ, Matrix.map_mul, Matrix.map_sub (algebraMap A F) (map_sub _),
    Matrix.map_one (algebraMap A F) (map_zero _) (map_one _)]

include hπ hE hC hZY in
/-- Field data from same source coefficients/inverse laws.
Every factorization/splitting input is derived later from these values. -/
theorem integralWallBlockFraction_rankData :
    let φ := algebraMap A F
    φ (π^s) ≠ 0 ∧ (L.gram.map φ).IsSymm ∧ IsUnit (E.map φ).det ∧
      g.matrix.map φ*g.inverse.map φ=1 ∧ g.inverse.map φ*g.matrix.map φ=1 ∧
      (g.matrix.map φ).transpose*L.gram.map φ*g.matrix.map φ=L.gram.map φ ∧
      WallBlock.coefficients (L.gram.map φ) ((1-g.matrix.map φ)*W.map φ) (W.map φ)=φ (π^s) • E.map φ ∧
      ((1-g.matrix.map φ)*W.map φ).transpose*L.gram.map φ=φ (π^s) • Y.map φ := by
  let φ := algebraMap A F
  have ha : φ (π^s) ≠ 0 := by
    intro hh
    apply pow_ne_zero s hπ
    apply IsFractionRing.injective A F
    simpa only [map_zero] using hh
  have hh : (L.gram.map φ).IsSymm := by
    change (L.gram.map φ).transpose=L.gram.map φ
    rw [← Matrix.transpose_map, L.gram_symmetric.eq]
  have he : IsUnit (E.map φ).det := by
    have hd : φ E.det=(E.map φ).det := φ.map_det E
    rw [← hd]
    exact hE.map φ
  let q := NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g
  have hc := congrArg (fun B => B.map φ) hC
  have hz := congrArg (fun B => B.map φ) hZY
  refine ⟨ha, hh, he, q.mul_inverse, q.inverse_mul, q.gram_eq, ?_, ?_⟩
  · simpa only [WallBlock.coefficients, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_sub φ (map_sub φ), Matrix.map_one φ (map_zero φ) (map_one φ),
      Matrix.map_smul' φ (π^s) E (map_mul φ)] using hc
  · simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_sub φ (map_sub φ),
      Matrix.map_one φ (map_zero φ) (map_one φ),
      Matrix.map_smulₛₗ φ φ (π^s) (fun x => map_mul φ _ x)] using hz

/-- Same base-field image projection; B is constructed from Gram/inverse/image lifts, not a supplied operator on a replaced subspace. -/
def integralWallBlockFieldProjection : Matrix (Fin n) (Fin n) F :=
  WallBlockRanks.projection (1-g.matrix.map (algebraMap A F))
    (W.map (algebraMap A F)*(E.map (algebraMap A F))⁻¹)
    (WallBlockRanks.coordinateFactor (L.gram.map (algebraMap A F))
      (g.inverse.map (algebraMap A F)) ((algebraMap A F) (π^s)) (W.map (algebraMap A F)))

/-- Entire manuscript PD=I-u, with all base-field point matrices retained. -/
theorem integralWallBlockFieldProjection_image :
    L.integralWallBlockFieldProjection π s g W E*(1-g.matrix.map (algebraMap A F))=
      1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix := by
  obtain ⟨ha, _, _, hgv, hvg, hg, _, hz⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hf := WallBlockRanks.factor_equation (L.gram.map (algebraMap A F))
    (g.matrix.map (algebraMap A F)) (g.inverse.map (algebraMap A F))
    ((algebraMap A F) (π^s)) ha (W.map (algebraMap A F)) (Y.map (algebraMap A F)) hg hgv hvg hz
  rw [integralWallBlockFieldProjection, WallBlockRanks.projection_image _ _ _ _ hf,
    integralWallBlockScalarPoint_matrix, integralWallBlockZ_fraction]
  dsimp [WallBlock.factor]
  rw [← Matrix.mul_assoc]
  abel

include hπ hE hC hZY in
/-- Same full source image projection is idempotent, by constructed source splitting. -/
theorem integralWallBlockFieldProjection_idempotent :
    L.integralWallBlockFieldProjection π s g W E*L.integralWallBlockFieldProjection π s g W E=
      L.integralWallBlockFieldProjection π s g W E := by
  obtain ⟨ha, _, he, hgv, hvg, hg, hc, hz⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hf := WallBlockRanks.factor_equation (L.gram.map (algebraMap A F))
    (g.matrix.map (algebraMap A F)) (g.inverse.map (algebraMap A F))
    ((algebraMap A F) (π^s)) ha (W.map (algebraMap A F)) (Y.map (algebraMap A F)) hg hgv hvg hz
  have hs := WallBlockRanks.field_splitting (L.gram.map (algebraMap A F))
    (g.matrix.map (algebraMap A F)) (g.inverse.map (algebraMap A F))
    ((algebraMap A F) (π^s)) ha (W.map (algebraMap A F)) (E.map (algebraMap A F))
    (Y.map (algebraMap A F)) he hg hgv hvg hc hz
  exact WallBlockRanks.projection_idempotent _ _ _ _ hf hs.1

/-- First source eq3g identity for the same constructed integral factor. -/
theorem integralWallBlockPoint_rank :
    (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix).rank=j := by
  obtain ⟨ha, _, he, hgv, hvg, hg, hc, hz⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  rw [integralWallBlockScalarPoint_matrix, integralWallBlockZ_fraction]
  exact WallBlockRanks.field_factor_rank (L.gram.map (algebraMap A F))
    (g.matrix.map (algebraMap A F)) (g.inverse.map (algebraMap A F))
    ((algebraMap A F) (π^s)) ha (W.map (algebraMap A F)) (E.map (algebraMap A F))
    (Y.map (algebraMap A F)) he hg hgv hvg hc hz

/-- Exact whole corrected-image balance at F. No truncated subtraction. -/
theorem integralWallBlockPoint_corrected_rank_balance :
    (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse*
      g.matrix.map (algebraMap A F)).rank+j=(1-g.matrix.map (algebraMap A F)).rank := by
  obtain ⟨ha, hh, he, hgv, hvg, hg, hc, hz⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  rw [integralWallBlockScalarPoint_inverse, integralWallBlockZ_fraction]
  exact WallBlockRanks.field_corrected_rank_balance (L.gram.map (algebraMap A F))
    (g.matrix.map (algebraMap A F)) (g.inverse.map (algebraMap A F))
    ((algebraMap A F) (π^s)) ha (W.map (algebraMap A F)) (E.map (algebraMap A F))
    (Y.map (algebraMap A F)) hh he hg hgv hvg hc hz

/-- Second source eq3g identity on the same u inverse*g, justified by exact balance. -/
theorem integralWallBlockPoint_corrected_rank :
    (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse*
      g.matrix.map (algebraMap A F)).rank=(1-g.matrix.map (algebraMap A F)).rank-j := by
  have hb := L.integralWallBlockPoint_corrected_rank_balance π s hπ g W E Y hE hC hZY
  omega

/-- The corrected operand is the base-field point group product
u inverse*g, with both stored matrices and scalar base preserved. -/
theorem integralWallBlockPoint_corrected_group_rank :
    (1-(((L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F)⁻¹)*
      (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g)).matrix).rank=
        (1-g.matrix.map (algebraMap A F)).rank-j :=
  L.integralWallBlockPoint_corrected_rank π s hπ g W E Y hE hC hZY

/-- Both manuscript ranks, using the block factor/inverse. -/
theorem integralWallBlockPoint_ranks :
    (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix).rank=j ∧
      (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse*
        g.matrix.map (algebraMap A F)).rank=(1-g.matrix.map (algebraMap A F)).rank-j :=
  ⟨L.integralWallBlockPoint_rank π s hπ g W E Y hE hC hZY,
    L.integralWallBlockPoint_corrected_rank π s hπ g W E Y hE hC hZY⟩

include hπ hE hC hZY in
/-- Selected block cannot exceed moved-space rank. -/
theorem integralWallBlock_rank_bound : j ≤ (1-g.matrix.map (algebraMap A F)).rank := by
  have hb := L.integralWallBlockPoint_corrected_rank_balance π s hπ g W E Y hE hC hZY
  omega

/-- Every positive block gives strict rank decrease, including j=1/2. -/
theorem integralWallBlockPoint_corrected_rank_lt (hj : 0 < j) :
    (1-(L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse*
      g.matrix.map (algebraMap A F)).rank<(1-g.matrix.map (algebraMap A F)).rank := by
  have hb := L.integralWallBlockPoint_corrected_rank_balance π s hπ g W E Y hE hC hZY
  omega

section Uniformizer
variable {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
/-- Same manuscript DyadicBase entrypoint for both ranks; nonzero pi constructed
from the irreducibility, with no completeness or terminal bound. -/
theorem uniformizerWallBlock_ranks
    (hCD : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=D.uniformizer^s • E)
    (hZD : ((1-g.matrix)*W).transpose*L.gram=D.uniformizer^s • Y) :
    (1-(L.integralWallBlockScalarPoint D.uniformizer s D.uniformizer_irreducible.ne_zero
      g W E Y hE hCD hZD F).matrix).rank=j ∧
      (1-(L.integralWallBlockScalarPoint D.uniformizer s D.uniformizer_irreducible.ne_zero
        g W E Y hE hCD hZD F).inverse*g.matrix.map (algebraMap A F)).rank=
          (1-g.matrix.map (algebraMap A F)).rank-j :=
  L.integralWallBlockPoint_ranks D.uniformizer s D.uniformizer_irreducible.ne_zero g W E Y hE hCD hZD
end Uniformizer
end LocalDensityMass.BasedLattice
