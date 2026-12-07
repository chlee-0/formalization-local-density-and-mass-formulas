import LocalDensityMass.Lattice.CompleteFlagBasis
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SolvableRepresentationKernel
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExteriorFlagBoundaryStabilizer
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.StabilizerBorel
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable

/-! # Solvable points of the incident line stabilizer -/

noncomputable section

open AlgebraicGeometry Module Matrix TopologicalSpace WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagBoundarySolvability

open TauCeti TauCeti.Comodule TauCeti.HopfIdeal
open BorelQuotientProperSupplier ExteriorFlagBoundaryStabilizer

universe u

section Flags

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]

private theorem completeFlag_list {d : ℕ} (S : Fin (d + 1) → Submodule k M)
    (hmono : Monotone S) (hrank : ∀ i, finrank k (S i) = i.val) (hd : finrank k M = d) :
    (List.ofFn S).IsChain CompleteFlagBasis.step ∧ (List.ofFn S).head? = some ⊥ ∧
      (List.ofFn S).getLast? = some ⊤ := by
  have hbot : S 0 = ⊥ := Submodule.finrank_eq_zero.mp (hrank 0)
  have htop : S (Fin.last d) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((hrank (Fin.last d)).trans hd.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < d + 1 := by simpa only [List.length_ofFn] using hi
    have hs : CompleteFlagBasis.step (S ⟨i, by omega⟩) (S ⟨i + 1, hi'⟩) := by
      refine ⟨hmono (Nat.le_succ i), ?_⟩
      rw [hrank, hrank]
    simpa only [List.getElem_ofFn] using hs
  · simp only [List.ofFn_succ, List.head?_cons, hbot]
  · rw [List.ofFn_succ']
    simp [List.concat_eq_append, htop]

end Flags

variable {k M : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M]

/-- The matrix homomorphism of the base-point action on the carrier. -/
def pointMatrix {N : ℕ} (c : Basis (Fin N) k M) : WithConv (G →ₐ[k] k) →* GL (Fin N) k :=
  ((LinearMap.toMatrixAlgEquiv c).toMonoidHom.comp (basePointsRepresentation (H := G) M)).toHomUnits

theorem pointMatrix_entry {N : ℕ} (c : Basis (Fin N) k M)
    (g : WithConv (G →ₐ[k] k)) (i j : Fin N) :
    (pointMatrix G c g).val i j = c.repr (basePointsRepresentation M g (c j)) i := by
  change LinearMap.toMatrixAlgEquiv c (basePointsRepresentation M g) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply]

/-- Every point in the representation kernel belongs to the whole retained line stabilizer. -/
theorem pointMatrix_ker_le {N : ℕ} (c : Basis (Fin N) k M) (m : M) (B : HopfIdeal k G)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    (pointMatrix G c).ker ≤ CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k) := by
  intro g hg
  have he : basePointsRepresentation M g = 1 := by
    apply (LinearMap.toMatrixAlgEquiv c).injective
    rw [map_one]
    exact congrArg Units.val (MonoidHom.mem_ker.mp hg)
  rw [← hline]
  exact (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff G (k ∙ m) g).mpr (by
    rw [he, Module.End.one_eq_id, Submodule.map_id])

/-- Preserving all prefixes puts the represented subgroup in the upper triangular group. -/
theorem pointMatrix_image_le_upperTriangular {N : ℕ} (c : Basis (Fin N) k M)
    (D : Subgroup (WithConv (G →ₐ[k] k))) (s : List (Submodule k M))
    (hc : ∀ j : Fin N,
      Submodule.span k {v | ∃ i : Fin N, i.val < j.val + 1 ∧ c i = v} ∈ s)
    (hpres : ∀ g ∈ D, ∀ W ∈ s, W.map (basePointsRepresentation M g) = W) :
    D.map (pointMatrix G c) ≤ upperTriangularGroup (Fin N) k := by
  rintro _ ⟨g, hg, rfl⟩
  rw [UpperTriangularGroup.mem_iff]
  intro i j hji
  change j.val < i.val at hji
  let W := Submodule.span k {v | ∃ t : Fin N, t.val < j.val + 1 ∧ c t = v}
  have hW : W ≤ LinearMap.ker (c.coord i) := by
    apply Submodule.span_le.mpr
    rintro v ⟨t, ht, rfl⟩
    have hti : t ≠ i := by intro he; subst t; omega
    simp [LinearMap.mem_ker, Basis.repr_self, hti]
  have hj : c j ∈ W := Submodule.subset_span ⟨j, Nat.lt_succ_self j.val, rfl⟩
  have hgj : basePointsRepresentation M g (c j) ∈ W.map (basePointsRepresentation M g) :=
    Submodule.mem_map_of_mem hj
  rw [hpres g hg W (hc j)] at hgj
  rw [pointMatrix_entry]
  exact hW hgj

private theorem isSolvable_borelPoints (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B) :
    Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)) := by
  let Q := _root_.CommHopfAlgCat.quotient G.obj B
  have hgeo : geometricallySolvablePointsCommHopfAlgProperty k Q :=
    ((isBorelOverAlgClosed_iff k G B).mp hB).2.prop.geometricallySolvable
  let : Group.IsSolvable (WithConv (Q →ₐ[k] AlgebraicClosure k)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff _ _).mp hgeo
  let : Group.IsSolvable (NilpotentBorelInduction.kPoints Q) :=
    Group.isSolvable_of_isSolvable_injective
      (AlgHom.mapValue_injective (φ := Algebra.ofId k (AlgebraicClosure k))
        (FaithfulSMul.algebraMap_injective k (AlgebraicClosure k)))
  let e := StabilizerBorel.kPointsEquiv G.obj B
  exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

variable [Module.Finite k M] [IsAlgClosed k]

/-- The rational points of the whole stabilizer of the same closure witness are solvable. -/
theorem isSolvable_witnessClosureStabilizer_points {d : ℕ} (b : Basis (Fin d) k M)
    (m : M) (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (t : (exteriorFlagLine G b.flag).carrier) (ht : Module.IsUnimodular k t)
    (hz : projectiveOrbitMap (H := G) t ht (AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)) ∈
      closure (Set.range (projectiveOrbitMap (H := G) (exteriorFlagLine G b.flag).generator
        (exteriorFlagLine G b.flag).unimodular))) :
    Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ t).stabilizerHopfIdeal G) (CommAlgCat.of k k)) := by
  obtain ⟨S, hmono, hrank, hS⟩ := exists_flag_preserved_by_witnessClosureStabilizer G b t ht hz
  have hd : finrank k M = d := by simpa only [Fintype.card_fin] using finrank_eq_card_basis b
  obtain ⟨hchain, hhead, hlast⟩ := completeFlag_list S hmono hrank hd
  obtain ⟨N, c, hc⟩ := CompleteFlagBasis.basis_of_flag (List.ofFn S) hchain hhead hlast
  let D := CommHopfAlgCat.quotientPointsSubgroup G.obj ((k ∙ t).stabilizerHopfIdeal G) (CommAlgCat.of k k)
  let f := pointMatrix G c
  have himage : D.map f ≤ upperTriangularGroup (Fin N) k := by
    apply pointMatrix_image_le_upperTriangular G c D (List.ofFn S) hc
    intro g hg W hW
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
    exact hS g hg i
  have hker := pointMatrix_ker_le G c m B hline
  let : Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)) :=
    isSolvable_borelPoints G B hB
  let : Group.IsSolvable f.ker := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hker)
  let : Group.IsSolvable (D.map f) := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective himage)
  exact LocalDensityMass.SolvableRepresentationKernel.subgroup_solvable f D

/-- Solvability of the geometric point group of the whole closure-witness stabilizer. -/
theorem geometricallySolvable_witnessClosureStabilizer {d : ℕ} (b : Basis (Fin d) k M)
    (m : M) (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (t : (exteriorFlagLine G b.flag).carrier) (ht : Module.IsUnimodular k t)
    (hz : projectiveOrbitMap (H := G) t ht (AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)) ∈
      closure (Set.range (projectiveOrbitMap (H := G) (exteriorFlagLine G b.flag).generator
        (exteriorFlagLine G b.flag).unimodular))) :
    geometricallySolvablePointsCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient G.obj ((k ∙ t).stabilizerHopfIdeal G)) := by
  let I := (k ∙ t).stabilizerHopfIdeal G
  let Q := _root_.CommHopfAlgCat.quotient G.obj I
  let : Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k)) :=
    isSolvable_witnessClosureStabilizer_points G b m B hB hline t ht hz
  let : Group.IsSolvable (NilpotentBorelInduction.kPoints Q) :=
    Group.isSolvable_of_isSolvable_injective (f := (StabilizerBorel.kPointsEquiv G.obj I).toMonoidHom)
      (StabilizerBorel.kPointsEquiv G.obj I).injective
  let e : k ≃ₐ[k] AlgebraicClosure k :=
    AlgEquiv.ofBijective (Algebra.ofId k (AlgebraicClosure k))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
  exact Group.isSolvable_of_isSolvable_injective
    (AlgHom.mapValue_injective (H := Q) (φ := e.symm.toAlgHom) e.symm.injective)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagBoundarySolvability
