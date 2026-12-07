import LocalDensityMass.Geometry.Residual.ResidualTensorQuotientBasic
import LocalDensityMass.Geometry.Kernel.Quotients.IntrinsicKernelTensorAction
import LocalDensityMass.Geometry.Residual.TensorResidualProjectionBasic

/-! Quotient descent of the same norm tensor action. The
intrinsic kernel range, both inverses and every quotient coefficient are actual;
residue quadratic target/scheme comparisons are separate. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [CommRing S] [Algebra A S]

variable [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A S]

local instance originalSmoothResidualModuleFlat : Module.Flat A S := Algebra.Smooth.flat A S

theorem smoothPointNormTensorEquiv_one (i : ℕ) :
    L.smoothPointNormTensorEquiv D (S := S) i 1 = 1 := by
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  rw [(L.smoothPointNormTensorEquiv_coordinates D i 1 w).1,
    NaiveOrthogonal.Point.one_matrix, Matrix.one_mulVec]
  rfl

theorem smoothPointNormTensorEquiv_mul (i : ℕ) (p q : NaiveOrthogonal.Point L.gram S) :
    L.smoothPointNormTensorEquiv D i (p*q) =
      L.smoothPointNormTensorEquiv D i p * L.smoothPointNormTensorEquiv D i q := by
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  change L.scalarSubmoduleMap _ (L.smoothPointNormTensorEquiv D i (p*q) w) =
    L.scalarSubmoduleMap _ (L.smoothPointNormTensorEquiv D i p (L.smoothPointNormTensorEquiv D i q w))
  rw [(L.smoothPointNormTensorEquiv_coordinates D i (p*q) w).1,
    (L.smoothPointNormTensorEquiv_coordinates D i p _).1,
    (L.smoothPointNormTensorEquiv_coordinates D i q w).1,
    NaiveOrthogonal.Point.mul_matrix, Matrix.mulVec_mulVec]

theorem smoothPointNormTensorEquiv_natural {T : Type u} [CommRing T] [Algebra A T]
    [Algebra.Smooth A T] (i : ℕ) (φ : S →ₐ[A] T)
    (p : NaiveOrthogonal.Point L.gram S) (w : S ⊗[A] L.normLattice D.uniformizer i) :
    ScalarExtension.map φ (L.smoothPointNormTensorEquiv D i p w) =
      L.smoothPointNormTensorEquiv D i (NaiveOrthogonal.Point.map L.gram φ p)
        (ScalarExtension.map φ w) := by
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  rw [L.scalarSubmoduleMap_natural,
    (L.smoothPointNormTensorEquiv_coordinates D i (NaiveOrthogonal.Point.map L.gram φ p) _).1,
    L.scalarSubmoduleMap_natural, (L.smoothPointNormTensorEquiv_coordinates D i p w).1]
  exact _root_.funext fun k => φ.toRingHom.map_mulVec p.matrix (L.scalarSubmoduleMap _ w) k

/-- Automorphism of same S tensor_A V_i, obtained by exact intrinsic
kernel preservation rather than a quotient-action certificate. -/
def smoothPointResidualTensorEquiv (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    S ⊗[A] L.Residual D i ≃ₗ[S] S ⊗[A] L.Residual D i :=
  let J := LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S)
  let e := Submodule.Quotient.equiv J J (L.smoothPointNormTensorEquiv D i p)
    (L.smoothPointNormTensorEquiv_kernel_range D i p)
  L.tensorResidualPresentation D i ≪≫ₗ e ≪≫ₗ (L.tensorResidualPresentation D i).symm

/-- Both entire quotient squares commute with the projection. -/
theorem smoothPointResidualTensorEquiv_projection (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    L.smoothPointResidualTensorEquiv D i p (L.tensorResidualProjection D i w) =
      L.tensorResidualProjection D i (L.smoothPointNormTensorEquiv D i p w) ∧
    (L.smoothPointResidualTensorEquiv D i p).symm (L.tensorResidualProjection D i w) =
      L.tensorResidualProjection D i ((L.smoothPointNormTensorEquiv D i p).symm w) := by
  let J := LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S)
  let q := L.tensorResidualPresentation D (S := S) i
  let e := Submodule.Quotient.equiv J J (L.smoothPointNormTensorEquiv D i p)
    (L.smoothPointNormTensorEquiv_kernel_range D i p)
  constructor
  · apply q.injective
    change q (q.symm (e (q (L.tensorResidualProjection D i w)))) = _
    rw [q.apply_symm_apply]
    change e (L.tensorResidualPresentation D i (L.tensorResidualProjection D i w)) =
      L.tensorResidualPresentation D i (L.tensorResidualProjection D i (L.smoothPointNormTensorEquiv D i p w))
    rw [L.tensorResidualPresentation_projection, L.tensorResidualPresentation_projection]
    rfl
  · apply q.injective
    change q (q.symm (e.symm (q (L.tensorResidualProjection D i w)))) = _
    rw [q.apply_symm_apply]
    change e.symm (L.tensorResidualPresentation D i (L.tensorResidualProjection D i w)) =
      L.tensorResidualPresentation D i (L.tensorResidualProjection D i ((L.smoothPointNormTensorEquiv D i p).symm w))
    rw [L.tensorResidualPresentation_projection, L.tensorResidualPresentation_projection]
    rfl

/-- True group homomorphism into automorphisms of the same residual tensor,
with multiplication forced by the whole quotient square. -/
def smoothPointResidualTensorHom (i : ℕ) :
    NaiveOrthogonal.Point L.gram S →* (S ⊗[A] L.Residual D i ≃ₗ[S] S ⊗[A] L.Residual D i) where
  toFun := L.smoothPointResidualTensorEquiv D i
  map_one' := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨w, rfl⟩ := L.tensorResidualProjection_surjective D i z
    rw [(L.smoothPointResidualTensorEquiv_projection D i 1 w).1, L.smoothPointNormTensorEquiv_one]
    rfl

  map_mul' p q := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨w, rfl⟩ := L.tensorResidualProjection_surjective D i z
    change L.smoothPointResidualTensorEquiv D i (p*q) (L.tensorResidualProjection D i w) =
      L.smoothPointResidualTensorEquiv D i p
        (L.smoothPointResidualTensorEquiv D i q (L.tensorResidualProjection D i w))
    rw [(L.smoothPointResidualTensorEquiv_projection D i (p*q) w).1,
      (L.smoothPointResidualTensorEquiv_projection D i q w).1,
      (L.smoothPointResidualTensorEquiv_projection D i p _).1,
      L.smoothPointNormTensorEquiv_mul]
    rfl

/-- Full residual tensor group actions commute with all maps between genuine
smooth algebras; the map itself need not be flat or smooth. -/
theorem smoothPointResidualTensorEquiv_natural {T : Type u} [CommRing T] [Algebra A T]
    [Algebra.Smooth A T] (i : ℕ) (φ : S →ₐ[A] T)
    (p : NaiveOrthogonal.Point L.gram S) (z : S ⊗[A] L.Residual D i) :
    ScalarExtension.map φ (L.smoothPointResidualTensorEquiv D i p z) =
      L.smoothPointResidualTensorEquiv D i (NaiveOrthogonal.Point.map L.gram φ p)
        (ScalarExtension.map φ z) := by
  obtain ⟨w, rfl⟩ := L.tensorResidualProjection_surjective D i z
  rw [(L.smoothPointResidualTensorEquiv_projection D i p w).1,
    L.tensorResidualProjection_natural, L.tensorResidualProjection_natural,
    (L.smoothPointResidualTensorEquiv_projection D i (NaiveOrthogonal.Point.map L.gram φ p) _).1,
    L.smoothPointNormTensorEquiv_natural]

end LocalDensityMass.BasedLattice
