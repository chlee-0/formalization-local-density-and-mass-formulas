import LocalDensityMass.Foundations.FlatDescent.AffineMorphismDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterDifference
import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme

/-! Affine group cokernel UP from whole kernel and same Gamma FF.
No commutativity,finite type,reducedness or pointwise quotient premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineGroupQuotientDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  {E H Z : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj E] [GrpObj H] [GrpObj Z] [IsAffine E.left] [IsAffine H.left] [IsAffine Z.left]
  (q : E ⟶ H) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
  (g : E ⟶ Z) [IsMonHom g]

include hff in
/-- The unique regular factor has both group diagrams,reflected by the same pair cover. -/
theorem factor_isMonHom (a : H ⟶ Z) (ha : q ≫ a = g) : IsMonHom a := by
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  letI : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  letI : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q.left).mpr hff
  apply AffineFaithfulFlatReflection.hom_ext (q ⊗ₘ q)
    (AffineFaithfulFlatReflection.pair_coordinates q hf hs)
  rw [← Category.assoc,← IsMonHom.mul_hom q,Category.assoc,ha,IsMonHom.mul_hom g]
  rw [← Category.assoc,tensorHom_comp_tensorHom,ha]

variable {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (hkill : n ≫ g = 1)
include hk hkill in
/-- The whole kernel UP identifies every equal-image pair,including infinitesimals. -/
theorem fibre_invariant (X : Over (NaiveOrthogonal.Base (A := k))) (p r : X ⟶ E)
    (h : p ≫ q = r ≫ q) : p ≫ g = r ≫ g := by
  have hd := KernelCharacterDifference.difference_inclusion q n hk p r h
  have he := congrArg (fun v => v ≫ g) hd
  rw [MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,hkill,MonObj.comp_one] at he
  exact inv_mul_eq_one.mp he.symm

include hff hk hkill in
/-- Every affine group map killing the whole kernel has ONE group factor. -/
theorem exists_unique_group_factor : ∃! a : H ⟶ Z, IsMonHom a ∧ q ≫ a = g := by
  obtain ⟨a,ha,hu⟩ := AffineMorphismDescent.exists_unique_factor_of_faithfullyFlat q g hff (fibre_invariant q g n hk hkill)
  exact ⟨a,⟨factor_isMonHom q hff g a ha,ha⟩,fun b hb => hu b hb.2⟩
end LocalDensityMass.AffineGroupQuotientDescent
