import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.DualWeightChartCoordinates
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Fibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme

/-! # Universal source pullbacks of a dual weight chart

On the product of the whole subgroup with the ambient group, left
multiplication and second projection pull back the chart to the same
open. The comparison also holds for the chart of the retained orbit
after the orbit map from the group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightChartPullback

open LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightChartCoordinates

private theorem tensor_leftMul_apply_of_tmul {R H Q : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] [CommRing Q] [Algebra R Q]
    (q : H →ₐ[R] Q) (c : H) (a : Q)
    (h : TensorProduct.map q.toLinearMap LinearMap.id (Coalgebra.comul (R := R) c) =
        a ⊗ₜ[R] c) :
    ((Algebra.TensorProduct.map q (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)) c =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := H)) a *
        (Algebra.TensorProduct.includeRight (R := R) (A := Q)) c := by
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id, h]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem spec_basicOpen_eq_of_unit_mul {A : Type*} [CommRing A] {x y a : A}
    (ha : IsUnit a) (h : x = a * y) :
    (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv y) := by
  change (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv.hom x) =
    (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv.hom y)
  rw [h, map_mul, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ (ha.map (Scheme.ΓSpecIso (.of A)).inv.hom), top_inf_eq]

universe u

/-- The coordinate map of left multiplication by the subgroup cut out by
the whole ideal, on its product with the ambient group. -/
def subgroupLeftMul {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (I : HopfIdeal R H) : H →ₐ[R] (H ⧸ I.toIdeal) ⊗[R] H :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R H)).comp
    (Bialgebra.comulAlgHom R H)

section Chart

variable {R H M : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M] [Module.Finite R M] [Module.Projective R M]

attribute [local instance] TauCeti.Comodule.dual

/-- Universal left multiplication and second projection pull the ambient
degree-one chart back to the same open on the whole subgroup product. -/
theorem projectiveOrbitMap_preimage_basicOpen_ι_subgroupLeftMul
    (I : HopfIdeal R H) (χ : GroupLike R (H ⧸ I.toIdeal))
    (φ : Module.Dual R M) (hφ : φ ∈ I.weightSpace (Module.Dual R M) χ)
    (m : M) (hm : Module.IsUnimodular R m) :
    (Spec.map (CommRingCat.ofHom (subgroupLeftMul I).toRingHom) ≫
        projectiveOrbitMap (H := H) m hm) ⁻¹ᵁ
        Proj.basicOpen _ (SymmetricAlgebra.ι R (Module.Dual R M) φ) =
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := H ⧸ I.toIdeal) (B := H)).toRingHom) ≫
        projectiveOrbitMap (H := H) m hm) ⁻¹ᵁ
        Proj.basicOpen _ (SymmetricAlgebra.ι R (Module.Dual R M) φ) := by
  let a := _root_.HopfAlgebraStruct.antipode R χ.val
  have ha : IsUnit a := by
    change IsUnit (_root_.HopfAlgebra.antipodeAlgHom R (H ⧸ I.toIdeal) χ.val)
    exact χ.2.isUnit.map (_root_.HopfAlgebra.antipodeAlgHom R (H ⧸ I.toIdeal))
  simp only [SpecMap_projectiveOrbitMap_preimage_basicOpen_ι, subgroupLeftMul]
  exact spec_basicOpen_eq_of_unit_mul
    (ha.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := H)))
    (tensor_leftMul_apply_of_tmul (Ideal.Quotient.mkₐ R I.toIdeal) _ a
      (map_comul_left_matrixCoefficient_of_dual_weight I χ φ hφ m))

end Chart

section Retained

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

attribute [local instance] TauCeti.Comodule.dual

/-- The two source pullbacks agree for the chart of the retained
orbit, using its factorization of the projective orbit map. -/
theorem toProjectiveOrbit_preimage_basicOpen_ι_subgroupLeftMul
    (I : HopfIdeal k H) (χ : GroupLike k (H ⧸ I.toIdeal))
    (φ : Module.Dual k M) (hφ : φ ∈ I.weightSpace (Module.Dual k M) χ)
    (m : M) (hm : Module.IsUnimodular k m) :
    (Spec.map (CommRingCat.ofHom (subgroupLeftMul I).toRingHom) ≫
        toProjectiveOrbit (H := H) m hm) ⁻¹ᵁ
        (projectiveOrbitι (H := H) m hm ⁻¹ᵁ
          Proj.basicOpen _ (SymmetricAlgebra.ι k (Module.Dual k M) φ)) =
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := H ⧸ I.toIdeal) (B := H)).toRingHom) ≫
        toProjectiveOrbit (H := H) m hm) ⁻¹ᵁ
        (projectiveOrbitι (H := H) m hm ⁻¹ᵁ
          Proj.basicOpen _ (SymmetricAlgebra.ι k (Module.Dual k M) φ)) := by
  simpa only [← Scheme.Hom.comp_preimage, Category.assoc, toProjectiveOrbit_projectiveOrbitι] using
    projectiveOrbitMap_preimage_basicOpen_ι_subgroupLeftMul I χ φ hφ m hm

end Retained

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightChartPullback
