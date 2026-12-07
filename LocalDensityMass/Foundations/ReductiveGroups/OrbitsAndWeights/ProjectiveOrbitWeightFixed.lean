import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Topology.Continuous
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Homogeneous

/-! # The fixed orbit point of a weight line

At the counit the ambient projective orbit map represents the line of the
weight vector. A torus point scales that vector by a unit, so the ambient
translation fixes its projective point. The orbit inclusion detects the
same equality and closedness on the retained orbit scheme.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitWeightFixed

/-- A continuous injection reflects closedness of the singleton of a point. -/
theorem isClosed_singleton_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    {x : X} (hx : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) := by
  have he : f ⁻¹' ({f x} : Set Y) = {x} := by
    rw [← Set.image_singleton, hi.preimage_image]
  rw [← he]
  exact hx.preimage hf

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

/-- A rational point of a diagonalizable subgroup acts on a weight vector by evaluation
of the character, for the representation restricted by the given bialgebra map. -/
theorem basePointsRepresentation_mapDomain_eq_smul {k H X M : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommGroup X] [AddCommGroup M] [Module k M]
    [Comodule k H M] (π : H →ₐc[k] MonoidAlgebra k X)
    (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) {χ : X} {v : M}
    (hv : v ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ) :
    basePointsRepresentation (H := H) M
      (BialgHom.mapDomain (R := k) (H₁ := H) (H₂ := MonoidAlgebra k X) (A := k) π t) v =
      t.ofConv (MonoidAlgebra.single χ (1 : k)) • v := by
  rw [basePointsRepresentation_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace M π t.ofConv (1 : k) hv]
  simp only [one_mul, TensorProduct.lid_tmul]

universe u

/-- A point of the retained orbit with ambient line given by a weight vector is closed
and fixed by the translations of the rational diagonalizable subgroup. -/
theorem closed_fixed_of_weight_line {k H M : Type u} {X : Type*}
    [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommGroup X] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (π : H →ₐc[k] MonoidAlgebra k X) (m : M) (hm : Module.IsUnimodular k m)
    {χ : X} (v : M) (hv : Module.IsUnimodular k v)
    (hvχ : v ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ)
    (x : projectiveOrbitScheme (H := H) m hm)
    (hx : projectiveOrbitι (H := H) m hm x = projectiveOrbitMap (H := H) v hv
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H))) :
    x ∈ closedPoints (projectiveOrbitScheme (H := H) m hm) ∧
      ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectiveOrbitTranslation (H := H) m hm
          (BialgHom.mapDomain (R := k) (H₁ := H) (H₂ := MonoidAlgebra k X) (A := k) π t)).hom x = x := by
  let j := projectiveOrbitι (H := H) m hm
  have hj : Function.Injective j := j.isEmbedding.injective
  have hclosed : j x ∈ closedPoints _ :=
    (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq (H := H) (j x)).mpr
      ⟨v, hv, hx.symm⟩
  refine ⟨isClosed_singleton_of_image j.continuous hj hclosed, ?_⟩
  intro t
  let g := BialgHom.mapDomain (R := k) (H₁ := H) (H₂ := MonoidAlgebra k X) (A := k) π t
  apply hj
  have he := congrArg (fun f : projectiveOrbitScheme (H := H) m hm ⟶ _ ↦ f x)
    (projectiveOrbitTranslation_hom_ι m hm g)
  simp only [Scheme.Hom.comp_apply] at he
  have h1 : (1 : WithConv (H →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H := by
    simp only [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]
  change j ((projectiveOrbitTranslation (H := H) m hm g).hom x) = j x
  rw [he, hx, ← h1, projectivePointTranslation_projectiveOrbitMap_kernelPoint, mul_one]
  apply (projectiveOrbitMap_kernelPoint_eq_iff_span_eq v hv v hv g 1).mpr
  rw [map_one, Module.End.one_apply]
  change k ∙ basePointsRepresentation (H := H) M
    (BialgHom.mapDomain (R := k) (H₁ := H) (H₂ := MonoidAlgebra k X) (A := k) π t) v = k ∙ v
  rw [basePointsRepresentation_mapDomain_eq_smul π t hvχ]
  apply Submodule.span_singleton_smul_eq
  change IsUnit ((t.ofConv.toMonoidHom.comp (MonoidAlgebra.of k X)) χ)
  exact (Group.isUnit χ).map _

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitWeightFixed
