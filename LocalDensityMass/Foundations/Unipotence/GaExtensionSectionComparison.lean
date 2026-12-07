import LocalDensityMass.Foundations.Unipotence.GaExtensionSectionCocycle

/-! The inverse section coordinates and their whole multiplication law.
No group-law splitting or multiplication-preserving section is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaExtensionSectionComparison
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance comparisonGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[H]) (s : H ⟶ E) (hs : s ≫ f = 𝟙 H)

/-- Difference from the same section, not a supplied coordinate. -/
def coordinate {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) : X ⟶ AdditiveGroupScheme.object k :=
  GaExtensionDifference.difference f i hk ((p ≫ f) ≫ s) p (by
    rw [Category.assoc,Category.assoc,hs,Category.comp_id])

theorem coordinate_inclusion {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    coordinate f i hk s hs p ≫ i = ((p ≫ f) ≫ s)⁻¹ * p :=
  GaExtensionDifference.difference_inclusion _ _ _ _ _ _

theorem coordinate_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) (p : X ⟶ E) :
    a ≫ coordinate f i hk s hs p = coordinate f i hk s hs (a ≫ p) := by
  apply hk.hom_ext
  · simp only [Category.assoc,coordinate_inclusion,MonObj.comp_mul,GrpObj.comp_inv]
  · exact Subsingleton.elim _ _

def reconstruct {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : X ⟶ H) (t : X ⟶ AdditiveGroupScheme.object k) : X ⟶ E := (a ≫ s)*(t ≫ i)

include hk hs in
theorem reconstruct_projection {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : X ⟶ H) (t : X ⟶ AdditiveGroupScheme.object k) : reconstruct i s a t ≫ f = a := by
  rw [reconstruct,MonObj.mul_comp]
  simp only [Category.assoc,hs,Category.comp_id,GaExtensionDifference.kernel_identity f i hk,MonObj.comp_one,mul_one]

theorem reconstruct_coordinate {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    reconstruct i s (p ≫ f) (coordinate f i hk s hs p) = p := by
  rw [reconstruct,coordinate_inclusion]
  exact mul_inv_cancel_left _ _

theorem coordinate_reconstruct {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : X ⟶ H) (t : X ⟶ AdditiveGroupScheme.object k) :
    coordinate f i hk s hs (reconstruct i s a t) = t := by
  apply hk.hom_ext
  · rw [coordinate_inclusion,reconstruct_projection f i hk s hs,reconstruct]
    exact inv_mul_cancel_left _ _
  · exact Subsingleton.elim _ _

/-- Every scheme point is recovered by both coordinates. -/
theorem point_ext {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E)
    (hf : p ≫ f = q ≫ f) (ht : coordinate f i hk s hs p = coordinate f i hk s hs q) : p=q := by
  rw [← reconstruct_coordinate f i hk s hs p,← reconstruct_coordinate f i hk s hs q,hf,ht]

def toProduct : E ⟶ H ⊗ AdditiveGroupScheme.object k := lift f (coordinate f i hk s hs (𝟙 E))
def fromProduct : H ⊗ AdditiveGroupScheme.object k ⟶ E := reconstruct i s (fst _ _) (snd _ _)

include hk hs in
theorem fromProduct_projection : fromProduct i s ≫ f = fst _ _ := reconstruct_projection f i hk s hs _ _

theorem to_from : toProduct f i hk s hs ≫ fromProduct i s = 𝟙 E := by
  rw [fromProduct,reconstruct,toProduct,MonObj.comp_mul,← Category.assoc,lift_fst,← Category.assoc,lift_snd]
  simpa only [Category.id_comp,reconstruct] using reconstruct_coordinate f i hk s hs (𝟙 E)

theorem from_to : fromProduct i s ≫ toProduct f i hk s hs = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,toProduct,lift_fst,fromProduct_projection f i hk s hs,Category.id_comp]
  · rw [Category.assoc,toProduct,lift_snd,coordinate_comp,Category.comp_id,fromProduct,coordinate_reconstruct,Category.id_comp]

/-- Scheme isomorphism. The product carries its cocycle correction below. -/
def schemeIso : E ≅ H ⊗ AdditiveGroupScheme.object k :=
  ⟨toProduct f i hk s hs,fromProduct i s,to_from f i hk s hs,from_to f i hk s hs⟩

variable (hu : η[H] ≫ s = η[E])
include hu in
theorem coordinate_one {X : Over (NaiveOrthogonal.Base (A := k))} :
    coordinate f i hk s hs (1 : X ⟶ E) = 1 := by
  apply hk.hom_ext
  · rw [coordinate_inclusion,MonObj.one_comp,GaExtensionSectionCocycle.section_one s hu,inv_one,one_mul,MonObj.one_comp]
  · exact Subsingleton.elim _ _

include hu in
theorem coordinate_kernel {X : Over (NaiveOrthogonal.Base (A := k))} (a : X ⟶ AdditiveGroupScheme.object k) :
    coordinate f i hk s hs (a ≫ i) = a := by
  apply hk.hom_ext
  · have hf : (a ≫ i) ≫ f = 1 := by
      rw [Category.assoc,GaExtensionDifference.kernel_identity f i hk,MonObj.comp_one]
    rw [coordinate_inclusion,hf,GaExtensionSectionCocycle.section_one s hu,inv_one,one_mul]
  · exact Subsingleton.elim _ _

/-- Positive section defect is the entire correction to the product. -/
theorem coordinate_mul [IsCommMonObj E] {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    coordinate f i hk s hs (p*q) =
      coordinate f i hk s hs p * coordinate f i hk s hs q *
        GaExtensionSectionCocycle.defect f i hk s hs (p ≫ f) (q ≫ f) := by
  apply hk.hom_ext
  · simp only [MonObj.mul_comp,coordinate_inclusion,GaExtensionSectionCocycle.defect_inclusion]
    simp [Category.assoc,mul_assoc,mul_left_comm,mul_comm]
  · exact Subsingleton.elim _ _

/-- The second coordinate on every scheme test. -/
def value {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) : NaiveOrthogonal.globalRing X :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X (coordinate f i hk s hs p)).toAdd

theorem value_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) (p : X ⟶ E) :
    NaiveOrthogonal.globalPullback a (value f i hk s hs p) = value f i hk s hs (a ≫ p) := by
  have hn := congrArg Multiplicative.toAdd (AdditiveGroupScheme.schemePoints_comp k a (coordinate f i hk s hs p))
  change (AdditiveGroupScheme.schemePointsMulEquiv k Y (a ≫ coordinate f i hk s hs p)).toAdd =
    NaiveOrthogonal.globalPullback a ((AdditiveGroupScheme.schemePointsMulEquiv k X (coordinate f i hk s hs p)).toAdd) at hn
  simpa only [coordinate_comp,value] using hn.symm

include hu in
theorem value_one {X : Over (NaiveOrthogonal.Base (A := k))} : value f i hk s hs (1 : X ⟶ E) = 0 := by
  rw [value,coordinate_one f i hk s hs hu,AdditiveGroupScheme.schemePoints_one]

include hu in
theorem value_kernel {X : Over (NaiveOrthogonal.Base (A := k))} (a : X ⟶ AdditiveGroupScheme.object k) :
    value f i hk s hs (a ≫ i) = (AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd := by
  rw [value,coordinate_kernel f i hk s hs hu]

theorem value_mul [IsCommMonObj E] {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    value f i hk s hs (p*q) = value f i hk s hs p + value f i hk s hs q +
      (AdditiveGroupScheme.schemePointsMulEquiv k X
        (GaExtensionSectionCocycle.defect f i hk s hs (p ≫ f) (q ≫ f))).toAdd := by
  simp only [value,coordinate_mul,AdditiveGroupScheme.schemePoints_mul]

end LocalDensityMass.GaExtensionSectionComparison
