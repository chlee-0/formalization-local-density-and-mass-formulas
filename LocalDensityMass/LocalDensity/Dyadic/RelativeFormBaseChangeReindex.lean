import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open scoped TensorProduct

variable {O F P Q I J H : Type*} [CommRing O] [Field F] [Algebra O F]
  [AddCommGroup P] [Module O P] [AddCommGroup Q] [Module F Q]

/-- Reindexing the scalar extension of an integral basis commutes with
reindexing before scalar extension. -/
theorem choFinal_baseChange_map_reindex (b : Module.Basis I O P)
    (E : F ⊗[O] P ≃ₗ[F] Q) (e : I ≃ J) :
    ((b.baseChange F).map E).reindex e = ((b.reindex e).baseChange F).map E := by
  apply DFunLike.ext
  intro j
  calc
    _ = ((b.baseChange F).map E) (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = E ((1 : F) ⊗ₜ[O] b (e.symm j)) :=
      (Module.Basis.map_apply (b.baseChange F) E _).trans
        (congrArg (fun y => E y) (Module.Basis.baseChange_apply F b _))
    _ = E ((1 : F) ⊗ₜ[O] (b.reindex e) j) :=
      congrArg (fun y => E ((1 : F) ⊗ₜ[O] y)) (Module.Basis.reindex_apply b e j).symm
    _ = (((b.reindex e).baseChange F).map E) j :=
      ((Module.Basis.map_apply ((b.reindex e).baseChange F) E j).trans
        (congrArg (fun y => E y) (Module.Basis.baseChange_apply F (b.reindex e) j))).symm

/-- Two successive index changes in the field basis can be performed
as one index change of the integral basis. -/
theorem choFinal_baseChange_map_reindex_twice (b : Module.Basis I O P)
    (E : F ⊗[O] P ≃ₗ[F] Q) (e : I ≃ J) (f : J ≃ H) (g : I ≃ H)
    (h : ∀ j, e.symm (f.symm j) = g.symm j) :
    (((b.baseChange F).map E).reindex e).reindex f = ((b.reindex g).baseChange F).map E := by
  calc
    _ = ((b.baseChange F).map E).reindex g := by
      apply DFunLike.ext
      intro j
      rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
        Module.Basis.reindex_apply, h]
    _ = _ := choFinal_baseChange_map_reindex b E g

end LocalDensityMass.Manuscript.Section08
