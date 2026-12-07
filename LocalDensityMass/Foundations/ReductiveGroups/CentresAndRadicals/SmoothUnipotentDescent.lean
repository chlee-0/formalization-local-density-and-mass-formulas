import TauCeti.Algebra.AlgebraicGroup.Unipotent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.Basic

/-! # Smooth geometric unipotence descends along field extensions

Ascent is `smoothUnipotentCommHopfAlgProperty.baseChange` in TauCeti. For any
field extension `K/k` and finite-type commutative Hopf algebra `H` over `k`, if `K ⊗[k] H` is
smooth with every geometric point unipotent, then so is `H` (`smoothUnipotent_of_baseChange`).

Proof (the ascent argument in reverse): smoothness descends along the faithfully flat `k → K`
(Mathlib `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`). For a faithful comodule
`M` with basis `b`, `K ⊗[k] H` is reduced (smooth), so the characteristic polynomial of the
universal coefficient matrix of `b_K` is a power of `X - 1`; it is the image of that of `b`
along the injective `includeRight`, hence the same holds over `k`, and the faithful criterion
makes every geometric point of `H` unipotent. -/

open Module WithConv TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.SmoothUnipotentDescent

universe u

noncomputable section

/-- Smooth unipotence descent: smooth geometric unipotence descends along any field extension. -/
theorem smoothUnipotent_of_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hK : smoothUnipotentCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    smoothUnipotentCommHopfAlgProperty k H := by
  have hK' := (smoothUnipotentCommHopfAlgProperty_iff K _).mp hK
  rw [smoothUnipotentCommHopfAlgProperty_iff]
  have hsmK : Algebra.Smooth K (K ⊗[k] (H : Type u)) := hK'.1
  refine ⟨Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K, ?_⟩
  obtain ⟨M, d, b, hb⟩ := TauCeti.Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom
    (k := k) (H := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let _ : Module.Free k M := Module.Free.of_basis b
  let _ : Module.Finite k M := Module.Finite.of_basis b
  have hM : TauCeti.Comodule.IsFaithful (k := k) (H := H) (V := M) :=
    (TauCeti.Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).2 hb
  let _ := TauCeti.Comodule.baseChange (R := k) (H := H) (M := M) K
  let _ : Module.Free K (K ⊗[k] M) := Module.Free.of_basis (b.baseChange K)
  let _ : Module.Finite K (K ⊗[k] M) := Module.Finite.of_basis (b.baseChange K)
  have hsmObj : Algebra.Smooth K
      ((FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj : Type u) := hK'.1
  have _ : IsReduced ((FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj : Type u) :=
    TauCeti.isReduced_of_smooth K _
  have hgeomK : geometricallyUnipotentPointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj := by
    rw [geometricallyUnipotentPointsCommHopfAlgProperty_iff]
    exact hK'.2
  have hCK : (TauCeti.Comodule.coefficientMatrix (C := K ⊗[k] H) (b.baseChange K)).charpoly =
      ((Polynomial.X - (1 : Polynomial K)) ^ Module.finrank K (K ⊗[k] M)).map
        (algebraMap K (K ⊗[k] H)) := by
    simpa only using
      (geometricallyUnipotentPointsCommHopfAlgProperty.coefficientMatrix_charpoly_eq hgeomK
        (FGComoduleCat.of (R := K) (C := K ⊗[k] H) (K ⊗[k] M)) (b.baseChange K))
  let f : (H : Type u) →+* K ⊗[k] (H : Type u) :=
    (Algebra.TensorProduct.includeRight : (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom
  have hinj : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have hmatrix : (TauCeti.Comodule.coefficientMatrix (C := H) b).map
        ((TensorProduct.mk k K H) 1) =
      (TauCeti.Comodule.coefficientMatrix (C := H) b).map f := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply]
    rw [TensorProduct.mk_apply]
    exact (Algebra.TensorProduct.includeRight_apply _).symm
  have hC : (TauCeti.Comodule.coefficientMatrix (C := H) b).charpoly =
      ((Polynomial.X - (1 : Polynomial k)) ^ Module.finrank k M).map (algebraMap k H) := by
    apply Polynomial.map_injective f hinj
    rw [← Matrix.charpoly_map, ← hmatrix, ← TauCeti.Comodule.coefficientMatrix_baseChange, hCK]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Module.finrank_baseChange]
  intro g
  apply (TauCeti.HopfAlgebra.isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful
    (FGComoduleCat.of (R := k) (C := H) M) hM g).2
  exact TauCeti.Comodule.isUnipotent_pointsAction_of_coefficientMatrix_charpoly_eq g b hC

end

end LocalDensityMass.Foundations.ReductiveGroups.SmoothUnipotentDescent
