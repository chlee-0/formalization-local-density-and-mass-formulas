import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryBasic

/-! Thin ring-valued transport of the whole unit symmetry. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k M T U : Type u} [Field k] [CharP k 2]
  [AddCommGroup M] [Module k M] [Module.Free k M]
  {r : ℕ} (b : Basis (Fin r) k M) (Q : QuadraticForm k M)
  [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

/-- Both full point arrays follow the semilinear unit-symmetry formula over every ring. -/
theorem unitSymmetryPoint_natural (φ : T →ₐ[k] U) (v : T ⊗[k] M) (c : T)
    (hc : c * ScalarExtension.quadratic (T := T) Q v = 1) :
    pointMap b Q φ (unitSymmetryPoint b Q v c hc) =
      unitSymmetryPoint b Q (ScalarExtension.map φ v) (φ c)
        (by rw [ScalarExtension.quadratic_natural, ← map_mul, hc, map_one]) := by
  apply isometryPoint_natural
  intro z
  change ScalarExtension.map φ
    (z + (c * QuadraticMap.polar (ScalarExtension.quadratic Q) z v) • v) =
    ScalarExtension.map φ z +
      (φ c * QuadraticMap.polar (ScalarExtension.quadratic Q)
        (ScalarExtension.map φ z) (ScalarExtension.map φ v)) • ScalarExtension.map φ v
  rw [map_add, ScalarExtension.map_smul, map_mul, ← scalar_polar_natural Q]

end LocalDensityMass.QuadraticOrthogonal
