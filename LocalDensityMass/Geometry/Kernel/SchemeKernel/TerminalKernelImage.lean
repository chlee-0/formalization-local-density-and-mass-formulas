import LocalDensityMass.Geometry.Kernel.SchemeKernel.CanonicalKernelBasisBasic
import LocalDensityMass.Geometry.Kernel.Quotients.LocalEtaleKernelNormAction

/-! Terminal intrinsic-kernel image preservation from the full-rank basis/determinant, same smooth-source matrix detector, and local-etale whole kernel action. No receiving preservation certificate. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Basis and determinant plus terminal integral-point tests
preserve the entire unsaturated intrinsic-kernel tensor image. -/
theorem terminalPoint_preserves_intrinsic_image (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (v : Fin n → (L.geometricDilatationStage D m).carrier)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i)) := by
  let b := L.quadraticKernelAmbientBasis D i
  let W := L.submoduleBasisMatrix (L.quadraticKernelAmbient D i) b
  have hd : W.det ≠ 0 := L.submoduleBasisMatrix_det_ne_zero _ b
  have hvW : ∃ w, W.map (algebraMap A (L.geometricDilatationStage D m).carrier) *ᵥ w = v := by
    rw [← L.submoduleBasisMatrix_range _ b] at hv
    exact hv
  have ht := (L.geometricDilatationStage_matrix_range_iff_integralPoints D m hm W hd v).mp hvW
  rw [← L.submoduleBasisMatrix_range _ b]
  apply (L.geometricDilatationStage_matrix_range_iff_integralPoints D m hm W hd (p.matrix *ᵥ v)).mpr
  intro O _ _ _ _ _ g
  let q := NaiveOrthogonal.Point.map L.gram g p
  let vO : Fin n → O := fun k => g (v k)
  have hvO : vO ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
    rw [← L.submoduleBasisMatrix_range _ b]
    exact ht O g
  have hq : q.matrix *ᵥ vO ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) :=
    L.localEtalePoint_kernel_image D i q vO hvO
  rw [← L.submoduleBasisMatrix_range _ b] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, ?_⟩
  apply _root_.funext
  intro k
  exact (congrFun hw k).trans (g.toRingHom.map_mulVec p.matrix v k).symm

/-- Both universal matrices preserve the same complete intrinsic kernel
image over the terminal source, for every index. -/
theorem universalPoint_preserves_intrinsic_image (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (v : Fin n → (L.geometricDilatationStage D m).carrier)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i))) :
    (L.universalPoint D m).matrix *ᵥ v ∈ LinearMap.range
        (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i)) ∧
      (L.universalPoint D m).inverse *ᵥ v ∈ LinearMap.range
        (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i)) := by
  exact ⟨L.terminalPoint_preserves_intrinsic_image D m hm i (L.universalPoint D m) v hv,
    L.terminalPoint_preserves_intrinsic_image D m hm i (L.universalPoint D m)⁻¹ v hv⟩
end LocalDensityMass.BasedLattice
