import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import LocalDensityMass.Foundations.Unipotence.GaExtensionDifference
import Mathlib.Tactic.LinearCombination

/-! The multiplication defect of a normalized scheme section.
The section need not preserve multiplication. Commutativity is used on E. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaExtensionSectionCocycle
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance cocycleGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[H])
  (s : H ⟶ E) (hs : s ≫ f = 𝟙 H)

include hs in
/-- Both section products project to the same quotient product. -/
theorem same_fibre {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) :
    ((p*q) ≫ s) ≫ f = ((p ≫ s)*(q ≫ s)) ≫ f := by
  calc
    ((p*q) ≫ s) ≫ f = p*q := by rw [Category.assoc,hs,Category.comp_id]
    _ = ((p ≫ s)*(q ≫ s)) ≫ f := by
      rw [MonObj.mul_comp]
      simp only [Category.assoc,hs,Category.comp_id]

def defect {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) : X ⟶ AdditiveGroupScheme.object k :=
  GaExtensionDifference.difference f i hk ((p*q) ≫ s) ((p ≫ s)*(q ≫ s)) (same_fibre f s hs p q)

theorem defect_inclusion {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) :
    defect f i hk s hs p q ≫ i = ((p*q) ≫ s)⁻¹ * ((p ≫ s)*(q ≫ s)) :=
  GaExtensionDifference.difference_inclusion _ _ _ _ _ _

theorem defect_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ X) (p q : X ⟶ H) :
    a ≫ defect f i hk s hs p q = defect f i hk s hs (a ≫ p) (a ≫ q) := by
  apply hk.hom_ext
  · simp only [Category.assoc,defect_inclusion,MonObj.comp_mul,GrpObj.comp_inv]
    rw [← Category.assoc a (p*q) s,MonObj.comp_mul]
  · exact Subsingleton.elim _ _

include hs in
theorem quotient_comm [IsCommMonObj E] {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) : p*q=q*p := by
  have he := congrArg (fun t : X ⟶ E => t ≫ f) (mul_comm (p ≫ s) (q ≫ s))
  simpa only [MonObj.mul_comp,Category.assoc,hs,Category.comp_id] using he

theorem defect_symm [IsCommMonObj E] {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ H) :
    defect f i hk s hs p q = defect f i hk s hs q p := by
  apply hk.hom_ext
  · rw [defect_inclusion,defect_inclusion,quotient_comm f s hs p q,mul_comm (p ≫ s) (q ≫ s)]
  · exact Subsingleton.elim _ _

/-- The entire four-term Hochschild law comes from associativity and commutativity. -/
theorem defect_cocycle [IsCommMonObj E] {X : Over (NaiveOrthogonal.Base (A := k))} (p q r : X ⟶ H) :
    defect f i hk s hs q r * defect f i hk s hs p (q*r) =
      defect f i hk s hs (p*q) r * defect f i hk s hs p q := by
  apply hk.hom_ext
  · simp only [MonObj.mul_comp,defect_inclusion,mul_assoc p q r]
    simp [mul_assoc,mul_left_comm,mul_comm]
  · exact Subsingleton.elim _ _

variable (hu : η[H] ≫ s = η[E])
include hu in
theorem section_one {X : Over (NaiveOrthogonal.Base (A := k))} : (1 : X ⟶ H) ≫ s = 1 := by
  rw [Hom.one_def,Category.assoc,hu,Hom.one_def]

include hu in
theorem defect_one_left {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ H) :
    defect f i hk s hs 1 p = 1 := by
  apply hk.hom_ext
  · rw [defect_inclusion,one_mul,section_one s hu,one_mul,inv_mul_cancel,MonObj.one_comp]
  · exact Subsingleton.elim _ _

include hu in
theorem defect_one_right {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ H) :
    defect f i hk s hs p 1 = 1 := by
  apply hk.hom_ext
  · rw [defect_inclusion,mul_one,section_one s hu,mul_one,inv_mul_cancel,MonObj.one_comp]
  · exact Subsingleton.elim _ _

/-- Whole scalar coordinates on an arbitrary affine test,including nilpotents. -/
def scalar {T : Type u} [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ H) : T :=
  AffineEtaleReduction.coordinates (AdditiveGroupScheme.Ring k) (defect f i hk s hs p q)
    (AdditiveGroupScheme.coordinate k)

theorem scalar_global {T : Type u} [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ H) :
    (AdditiveGroupScheme.schemePointsMulEquiv k _ (defect f i hk s hs p q)).toAdd =
      (NaiveOrthogonal.affineOverHomEquiv T (AffineEtaleReduction.affine (A := k) T) (𝟙 _))
        (scalar f i hk s hs p q) := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) _
    (defect f i hk s hs p q)) (AdditiveGroupScheme.coordinate k) = _
  rw [← AffineEtaleReduction.affineMap_coordinates (AdditiveGroupScheme.Ring k) (defect f i hk s hs p q),
    AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
  rfl

theorem scalar_comp {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) (p q : AffineEtaleReduction.affine (A := k) T ⟶ H) :
    φ (scalar f i hk s hs p q) = scalar f i hk s hs
      (AffineEtaleReduction.affineMap φ ≫ p) (AffineEtaleReduction.affineMap φ ≫ q) := by
  unfold scalar
  rw [← defect_comp,AffineEtaleReduction.coordinates_comp]
  rfl

theorem scalar_symm [IsCommMonObj E] {T : Type u} [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ H) :
    scalar f i hk s hs p q = scalar f i hk s hs q p := by
  unfold scalar
  rw [defect_symm f i hk s hs p q]

theorem scalar_cocycle [IsCommMonObj E] {T : Type u} [CommRing T] [Algebra k T]
    (p q r : AffineEtaleReduction.affine (A := k) T ⟶ H) :
    scalar f i hk s hs q r + scalar f i hk s hs p (q*r) =
      scalar f i hk s hs (p*q) r + scalar f i hk s hs p q := by
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  rw [map_add,map_add,← scalar_global,← scalar_global,← scalar_global,← scalar_global,
    ← AdditiveGroupScheme.schemePoints_mul,← AdditiveGroupScheme.schemePoints_mul,defect_cocycle]

include hu in
theorem scalar_one_left {T : Type u} [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ H) : scalar f i hk s hs 1 p = 0 := by
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  rw [← scalar_global,defect_one_left f i hk s hs hu p,AdditiveGroupScheme.schemePoints_one,map_zero]

include hu in
theorem scalar_one_right {T : Type u} [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ H) : scalar f i hk s hs p 1 = 0 := by
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  rw [← scalar_global,defect_one_right f i hk s hs hu p,AdditiveGroupScheme.schemePoints_one,map_zero]
end LocalDensityMass.GaExtensionSectionCocycle
