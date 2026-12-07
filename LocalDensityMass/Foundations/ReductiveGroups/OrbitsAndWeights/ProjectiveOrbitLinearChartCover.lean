import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Topology.JacobsonSpace
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints

/-! # Standard chart coverage of a retained projective orbit

A prescribed family of linear coordinates that covers the rational orbit
also covers the orbit scheme. Pull the opens back to the Jacobson spectrum
of the group algebra, detect the cover on its closed points, and use the
full image identification of the orbit inclusion.
-/

noncomputable section

open TopologicalSpace

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLinearChartCover

/-- An open containing all closed points of a Jacobson space is the whole space. -/
theorem opens_eq_top_of_closedPoints_subset {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] (U : Opens X) (h : closedPoints X ⊆ (U : Set X)) : U = ⊤ := by
  apply le_antisymm le_top
  intro x _
  by_contra hx
  obtain ⟨y, hy, hyclosed⟩ := nonempty_inter_closedPoints
    (show ((U : Set X)ᶜ).Nonempty from ⟨x, hx⟩) U.isOpen.isClosed_compl.isLocallyClosed
  exact hy (h hyclosed)

open AlgebraicGeometry TauCeti TauCeti.Comodule WithConv

universe u v

/-- Rational nonvanishing of a family of covectors supplies an open cover of the whole
orbit scheme by the corresponding pulled-back standard projective opens. -/
theorem iSup_projectiveOrbit_linearChart_eq_top {k H M : Type u} {I : Type v}
    [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (φ : I → Module.Dual k M)
    (hnonzero : ∀ g : WithConv (H →ₐ[k] k),
      ∃ i, φ i (basePointsRepresentation (H := H) M g m) ≠ 0) :
    (⨆ i, projectiveOrbitι (H := H) m hm ⁻¹ᵁ Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
      (SymmetricAlgebra.ι k (Module.Dual k M) (φ i))) = ⊤ := by
  let q := projectiveOrbitMap (H := H) m hm
  let V (i : I) := Proj.basicOpen
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
    (SymmetricAlgebra.ι k (Module.Dual k M) (φ i))
  let U (i : I) : (Spec (.of H)).Opens := q ⁻¹ᵁ V i
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (CommRingCat.of H)) := by
    change JacobsonSpace (PrimeSpectrum H)
    infer_instance
  have hcover : (⨆ i, U i) = ⊤ := by
    apply opens_eq_top_of_closedPoints_subset
    intro x hx
    obtain ⟨f, rfl⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := k) x hx
    obtain ⟨i, hi⟩ := hnonzero (toConv f)
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    change SymmetricAlgebra.ι k (Module.Dual k M) (φ i) ∉
      (q (AlgHom.kernelPoint f)).asHomogeneousIdeal
    exact fun hmem ↦ hi ((ι_mem_projectiveOrbitMap_kernelPoint_iff m hm (toConv f) (φ i)).mp hmem)
  apply le_antisymm le_top
  intro y _
  have hy : projectiveOrbitι (H := H) m hm y ∈ Set.range q := by
    change projectiveOrbitι (H := H) m hm y ∈ Set.range (projectiveOrbitMap (H := H) m hm)
    rw [← range_projectiveOrbitι m hm]
    exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hy
  have hu : x ∈ (⨆ i, U i) := by
    rw [hcover]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hu
  refine Opens.mem_iSup.mpr ⟨i, ?_⟩
  change projectiveOrbitι (H := H) m hm y ∈ V i
  rw [← hx]
  exact hi

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLinearChartCover
