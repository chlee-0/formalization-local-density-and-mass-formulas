import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveModel
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.DualWeightChartPullback
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Left multiplication and fibers of the retained projective orbit

Over any commutative value algebra, a common subgroup component preserves
equality of the second components in the retained orbit. The result
uses the whole quotient algebra and the convolution product of points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLeftFibers

open DualWeightChartPullback

private theorem tensorPoint_comp_leftMul {R H Q A : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] [CommRing Q] [Algebra R Q] [CommRing A] [Algebra R A]
    (q : H →ₐ[R] Q) (r : Q ⊗[R] H →ₐ[R] A) :
    r.comp ((Algebra.TensorProduct.map q (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)) =
      (toConv ((r.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := H))).comp q) *
        toConv (r.comp (Algebra.TensorProduct.includeRight (R := R) (A := Q)))).ofConv := by
  let a := (r.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := H))).comp q
  let g := r.comp (Algebra.TensorProduct.includeRight (R := R) (A := Q))
  change _ = (toConv a * toConv g).ofConv
  have ht : r.comp (Algebra.TensorProduct.map q (AlgHom.id R H)) =
      Algebra.TensorProduct.lift a g (fun _ _ ↦ .all _ _) := by
    ext <;> simp [a, g]
  ext x
  change (r.comp (Algebra.TensorProduct.map q (AlgHom.id R H)))
    (Bialgebra.comulAlgHom R H x) = (toConv a * toConv g).ofConv x
  rw [ht, Bialgebra.comulAlgHom_apply, AlgHom.convMul_apply, ofConv_toConv, ofConv_toConv]

private theorem left_mul_coset_eq_iff {P : Type*} [Group P] (S : Subgroup P) (a g h : P) :
    (QuotientGroup.mk (a * g) : P ⧸ S) = QuotientGroup.mk (a * h) ↔
      (QuotientGroup.mk g : P ⧸ S) = QuotientGroup.mk h := by
  rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc g⁻¹, inv_mul_cancel_left]

universe u

/-- Two points of the whole subgroup product with the same first component
have equal left-product orbit morphisms exactly when their second components
have equal orbit morphisms. This holds over every commutative value algebra. -/
theorem retainedOrbit_subgroupLeftMul_fiber_iff {k M : Type u} [Field k] [IsAlgClosed k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k)
    [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
    (m : M) (hm : Module.IsUnimodular k m) (I : HopfIdeal k G)
    (A : CommAlgCat.{u} k) (r s : (G ⧸ I.toIdeal) ⊗[k] G →ₐ[k] A)
    (hfirst : r.comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := G)) =
      s.comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := G))) :
    Spec.map (CommRingCat.ofHom (r.comp (subgroupLeftMul I)).toRingHom) ≫
        toProjectiveOrbit (H := G) m hm =
      Spec.map (CommRingCat.ofHom (s.comp (subgroupLeftMul I)).toRingHom) ≫
        toProjectiveOrbit (H := G) m hm ↔
    Spec.map (CommRingCat.ofHom
        (r.comp (Algebra.TensorProduct.includeRight (R := k) (A := G ⧸ I.toIdeal))).toRingHom) ≫
        toProjectiveOrbit (H := G) m hm =
      Spec.map (CommRingCat.ofHom
        (s.comp (Algebra.TensorProduct.includeRight (R := k) (A := G ⧸ I.toIdeal))).toRingHom) ≫
        toProjectiveOrbit (H := G) m hm := by
  let hf := BorelProjectiveModel.borel_orbit_fiber_iff G ((k ∙ m).stabilizerHopfIdeal G) m hm rfl A
  simp only [subgroupLeftMul, tensorPoint_comp_leftMul, hfirst]
  rw [hf, ← ofConv_toConv (r.comp _), ← ofConv_toConv (s.comp _), hf, left_mul_coset_eq_iff]

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLeftFibers
