import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallMinimumBlock
import LocalDensityMass.Geometry.WallForm.WallBlockRanks
import LocalDensityMass.Geometry.WallForm.WallForm

/-! Minimal Wall blocks with integral Y and both retained ranks.
The point, uniformizer and full image form supply every input. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- The integral ambient pairing is nondegenerate, by faithful generic determinant. -/
theorem wallPairing_integral_nondegenerate : (L.wallPairing A).Nondegenerate := by
  change L.gram.toBilin'.Nondegenerate
  apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
  intro hz
  apply L.generic_det_ne_zero
  have hd : algebraMap A F L.gram.det=(L.gram.map (algebraMap A F)).det :=
    (algebraMap A F).map_det L.gram
  rw [← hd,hz,map_zero]

/-- Nonidentity g gives a genuinely nonzero entire Wall value ideal on M_g. -/
theorem wallValueIdeal_ne_bot (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    WallMinimumBlock.valueIdeal (L.wallForm g) ≠ ⊥ := by
  intro hI
  have hz : ∀ v w : L.wallSpace g, L.wallForm g v w=0 := by
    intro v w
    have hm : L.wallForm g v w ∈ WallMinimumBlock.valueIdeal (L.wallForm g) :=
      Ideal.subset_span ⟨(v,w),rfl⟩
    rw [hI] at hm
    exact hm
  have hd : ∀ x : Fin n → A, WallForm.moved (L.wallAutomorphism g) x=0 := by
    intro x
    exact L.wallPairing_integral_nondegenerate.1 _ (fun y => by
      change L.wallPairing A (L.wallImage g x).val y=0
      rw [← L.wallForm_eq3a g (L.wallImage g x) y]
      exact hz _ _)
  have hm : 1-g.matrix=0 := by
    ext i j
    have he := hd (Pi.single j 1)
    rw [L.wallMoved_eq] at he
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply, Matrix.zero_apply] using congrArg (fun z => z i) he
  exact hg (sub_eq_zero.mp hm).symm

variable [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

include hπ in
/-- Minimum scale, with nonzero value and no scale certificate supplied. -/
theorem exists_wallMinimumScale (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    ∃ s : ℕ, WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^s} := by
  obtain ⟨s,_,hs⟩ := DVR.idealExponent_spec π hπ (L.wallValueIdeal_ne_bot g hg)
  exact ⟨s,hs⟩

omit [IsDiscreteValuationRing A] in
/-- Every moved vector pairs integrally at the true minimum scale. -/
theorem wallMinimum_pairing_divides (g : NaiveOrthogonal.Point L.gram A) (s : ℕ)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^s})
    (v : L.wallSpace g) (x : Fin n → A) : π^s ∣ L.h v.val x := by
  have hm : L.h v.val x ∈ L.integralWallPairingIdeal g v := Ideal.subset_span ⟨x,rfl⟩
  rw [← L.integralWallForm_eq3c g v] at hm
  apply Ideal.mem_span_singleton.mp
  apply (show L.integralWallImageIdeal g v ≤ Ideal.span {π^s} from ?_) hm
  apply Ideal.span_le.mpr
  rintro a ⟨w,rfl⟩
  rw [← hs]
  exact Ideal.subset_span ⟨(v,w),rfl⟩

omit [IsDiscreteValuationRing A] in
/-- Whole selected image columns give integral row divisions, not a supplied Y. -/
theorem wallMinimum_integral_rows (g : NaiveOrthogonal.Point L.gram A) (s : ℕ)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^s})
    {j : ℕ} (v : Fin j → L.wallSpace g) :
    ∃ Y : Matrix (Fin j) (Fin n) A,
      Matrix.transpose (fun i r => (v r).val i)*L.gram=π^s • Y := by
  have hd : ∀ r i, π^s ∣ (Matrix.transpose (fun i r => (v r).val i)*L.gram) r i := by
    intro r i
    have hv := L.wallMinimum_pairing_divides π g s hs (v r) (Pi.single i 1)
    change π^s ∣ ∑ k, (v r).val k * L.gram k i
    simpa only [h, Matrix.toBilin'_apply', Matrix.mulVec_single_one, Matrix.col_apply,
      dotProduct] using hv
  choose Y hY using hd
  refine ⟨Y, ?_⟩
  ext r i
  exact hY r i

omit [IsDiscreteValuationRing A] in
/-- A selected unit line lies in B_s and satisfies the integral norm equation. -/
theorem wallMinimum_line_norm (g : NaiveOrthogonal.Point L.gram A) (s : ℕ)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^s})
    (v : L.wallSpace g) (a : A) (hv : L.wallForm g v v=π^s*a) :
    v.val ∈ L.normLattice π s ∧ L.Q v.val=(2*π^s)*a := by
  have hd := (L.wallForm_eq3b g v v).2
  change 2*L.wallForm g v v=L.h v.val v.val at hd
  have hq : L.Q v.val=(2*π^s)*a := by
    change L.h v.val v.val=(2*π^s)*a
    rw [← hd,hv]
    ring
  refine ⟨⟨?_,?_⟩,hq⟩
  · exact fun x => L.wallMinimum_pairing_divides π g s hs v x
  · rw [hq]
    exact dvd_mul_right _ _

/-- Source block data. Its public existence theorem constructs every field. -/
structure WallMinimumData (g : NaiveOrthogonal.Point L.gram A) where
  scale : ℕ
  rank : ℕ
  rank_small : rank=1 ∨ rank=2
  W : Matrix (Fin n) (Fin rank) A
  E : Matrix (Fin rank) (Fin rank) A
  Y : Matrix (Fin rank) (Fin n) A
  minimum_scale : WallMinimumBlock.valueIdeal (L.wallForm g)=Ideal.span {π^scale}
  unit : IsUnit E.det
  block : L.integralWallBlockC g W=π^scale • E
  rows : (L.integralWallBlockZ g W).transpose*L.gram=π^scale • Y
  binary_shape : rank=2 → (∀ r, π ∣ E r r) ∧
    ∀ r c, r ≠ c → π ∣ (E r c+E c r) ∧ IsUnit (E r c)

include hπ in
/-- A nonidentity isometry g determines a minimum-scale unary or binary block and
an integral matrix Y. -/
theorem exists_wallMinimumData (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    Nonempty (L.WallMinimumData π g) := by
  obtain ⟨s,hs⟩ := L.exists_wallMinimumScale π hπ g hg
  let B := WallMinimumBlock.normalized (L.wallForm g) (π^s) (pow_ne_zero s hπ.ne_zero)
    (WallMinimumBlock.divides (L.wallForm g) (π^s) hs)
  have hu : ∃ x y, IsUnit (B x y) := WallMinimumBlock.normalized_unit_value π hπ (L.wallForm g) s hs
  obtain ⟨j,v,hj,hE,hshape⟩ := WallMinimumBlock.small_block π hπ B hu
  have hv : ∀ r, ∃ x : Fin n → A, WallForm.moved (L.wallAutomorphism g) x=(v r).val :=
    fun r => (v r).property
  choose w hw using hv
  let W : Matrix (Fin n) (Fin j) A := fun i r => w r i
  let E : Matrix (Fin j) (Fin j) A := fun r c => B (v r) (v c)
  have hZ : L.integralWallBlockZ g W=(fun i r => (v r).val i) := by
    ext i r
    have he := hw r
    rw [L.wallMoved_eq] at he
    exact congrArg (fun z => z i) he
  have hC : L.integralWallBlockC g W=π^s • E := by
    ext r c
    rw [L.integralWallBlockC_wallForm]
    have hwr : L.wallImage g (fun i => W i r)=v r := Subtype.ext (hw r)
    have hwc : L.wallImage g (fun i => W i c)=v c := Subtype.ext (hw c)
    rw [hwr,hwc]
    exact WallMinimumBlock.normalized_spec _ _ _ _ _ _
  obtain ⟨Y,hY⟩ := L.wallMinimum_integral_rows π g s hs v
  exact ⟨⟨s,j,hj,W,E,Y,hs,hE,hC,by rw [hZ]; exact hY,hshape⟩⟩

/-- Same block isometry, with all former block-unit/scaled-Y inputs constructed. -/
def WallMinimumData.point {g : NaiveOrthogonal.Point L.gram A} (B : L.WallMinimumData π g)
    (hπ0 : π ≠ 0) : NaiveOrthogonal.Point L.gram A :=
  L.integralWallBlockPoint π B.scale hπ0 g B.W B.E B.Y B.unit B.block B.rows

omit [IsDiscreteValuationRing A] in
/-- Both F ranks, now for the source block data. -/
theorem WallMinimumData.ranks {g : NaiveOrthogonal.Point L.gram A} (B : L.WallMinimumData π g)
    (hπ0 : π ≠ 0) :
    (1-(B.point L π hπ0).matrix.map (algebraMap A F)).rank=B.rank ∧
    (1-(B.point L π hπ0).inverse.map (algebraMap A F)*g.matrix.map (algebraMap A F)).rank=
      (1-g.matrix.map (algebraMap A F)).rank-B.rank :=
  L.integralWallBlockPoint_ranks π B.scale hπ0 g B.W B.E B.Y B.unit B.block B.rows

omit [IsDiscreteValuationRing A] in
/-- Strict corrected F rank decrease for the selected unary/binary block. -/
theorem WallMinimumData.rank_lt {g : NaiveOrthogonal.Point L.gram A} (B : L.WallMinimumData π g)
    (hπ0 : π ≠ 0) :
    (1-(B.point L π hπ0).inverse.map (algebraMap A F)*g.matrix.map (algebraMap A F)).rank <
      (1-g.matrix.map (algebraMap A F)).rank :=
  L.integralWallBlockPoint_corrected_rank_lt π B.scale hπ0 g B.W B.E B.Y B.unit B.block B.rows
    (by rcases B.rank_small with h|h <;> omega)
/-- The minimum block chosen from its proved existence, without caller data. -/
def wallMinimumData (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) : L.WallMinimumData π g :=
  Classical.choice (L.exists_wallMinimumData π hπ g hg)

/-- Integral factor, with no unit/scaled-block/Y/rank hypothesis. -/
def wallMinimumPoint (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    NaiveOrthogonal.Point L.gram A :=
  (L.wallMinimumData π hπ g hg).point L π hπ.ne_zero

include hπ in
/-- Strict rank decrease, supplied by the internally selected block. -/
theorem wallMinimumPoint_rank_lt (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    (1-(L.wallMinimumPoint π hπ g hg).inverse.map (algebraMap A F)*g.matrix.map (algebraMap A F)).rank <
      (1-g.matrix.map (algebraMap A F)).rank :=
  (L.wallMinimumData π hπ g hg).rank_lt L π hπ.ne_zero

include hπ in
/-- The same proper base-field point group correction with exact additive rank balance. -/
theorem wallMinimumPoint_group_rank_balance (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    (1-((NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) (L.wallMinimumPoint π hπ g hg))⁻¹*
      NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g).matrix).rank+
      (L.wallMinimumData π hπ g hg).rank=(1-g.matrix.map (algebraMap A F)).rank := by
  let B := L.wallMinimumData π hπ g hg
  have hb := L.integralWallBlockPoint_corrected_rank_balance π B.scale hπ.ne_zero
    g B.W B.E B.Y B.unit B.block B.rows
  change (1-(L.integralWallBlockScalarPoint π B.scale hπ.ne_zero g B.W B.E B.Y
    B.unit B.block B.rows F).inverse*g.matrix.map (algebraMap A F)).rank+B.rank=
      (1-g.matrix.map (algebraMap A F)).rank
  exact hb

omit [IsDiscreteValuationRing A] in
/-- Matrix identity is equivalent to identity in the same point group. -/
theorem wallPoint_matrix_eq_one_iff (g : NaiveOrthogonal.Point L.gram A) : g.matrix=1 ↔ g=1 := by
  constructor
  · intro hg
    apply NaiveOrthogonal.Point.ext
    · exact hg
    · have hi := g.inverse_mul
      rw [hg,Matrix.mul_one] at hi
      exact hi
  · rintro rfl
    rfl

variable {κ : Type u} [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- Same DyadicBase supplies every minimal-scale/block/unit/Y premise for nonidentity g. -/
def uniformizerWallMinimumPoint (D : DyadicBase A κ) (g : NaiveOrthogonal.Point L.gram A)
    (hg : g ≠ 1) : NaiveOrthogonal.Point L.gram A :=
  L.wallMinimumPoint D.uniformizer D.uniformizer_irreducible g
    (fun hm => hg ((L.wallPoint_matrix_eq_one_iff g).mp hm))

/-- Strict F correction for the same source uniformizer and true group nonidentity. -/
theorem uniformizerWallMinimumPoint_rank_lt (D : DyadicBase A κ)
    (g : NaiveOrthogonal.Point L.gram A) (hg : g ≠ 1) :
    (1-(L.uniformizerWallMinimumPoint D g hg).inverse.map (algebraMap A F)*
      g.matrix.map (algebraMap A F)).rank<(1-g.matrix.map (algebraMap A F)).rank :=
  L.wallMinimumPoint_rank_lt D.uniformizer D.uniformizer_irreducible g
    (fun hm => hg ((L.wallPoint_matrix_eq_one_iff g).mp hm))

end LocalDensityMass.BasedLattice
