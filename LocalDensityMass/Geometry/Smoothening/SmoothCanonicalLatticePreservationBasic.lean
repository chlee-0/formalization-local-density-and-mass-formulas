import LocalDensityMass.Geometry.Smoothening.SmoothImagePointRestrictionBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.CanonicalKernelBasisBasic
import LocalDensityMass.Geometry.Kernel.Quotients.LocalEtaleKernelNormAction

/-! Smooth canonical image actions, with same local-etale norm/kernel proof bindings. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O]
  [Algebra.Etale A O] [IsLocalRing O]

/-- A receiving point preserves the exact old B_i tensor image. -/
theorem localEtalePoint_preserves_norm_image (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (v : Fin n → O)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)) := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨L.localEtaleNormPointAction D i p w,
    L.localEtaleNormPointAction_coordinates D i p w⟩

/-- The same receiving isometry preserves both conditions of Z_i,
and therefore the exact unsaturated Z_i tensor image. -/
theorem localEtalePoint_preserves_kernel_image (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (v : Fin n → O)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
  exact L.localEtalePoint_kernel_image D i p v hv

variable [IsAdicComplete (maximalIdeal A) A]
variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]

local instance smoothCanonicalModuleFlat : Module.Flat A S := Algebra.Smooth.flat A S

include D in
/-- The detector promotes a proved receiving image action to a universal
smooth-algebra image action. Generic basis and point conditions are explicit;
the public canonical entrypoints below construct every premise. -/
theorem smoothPoint_preserves_basis_image (M : Submodule A (Fin n → A))
    (b : Basis (Fin n) A M)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (p : NaiveOrthogonal.Point L.gram O)
      (v : Fin n → O), v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) M) →
        p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) M))
    (p : NaiveOrthogonal.Point L.gram S) (v : Fin n → S)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M)) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M) := by
  letI := D.residueField_finite
  let W := L.submoduleBasisMatrix M b
  have hd : W.det ≠ 0 := L.submoduleBasisMatrix_det_ne_zero M b
  have hvW : ∃ w : Fin n → S, W.map (algebraMap A S) *ᵥ w = v := by
    rw [← L.submoduleBasisMatrix_range M b] at hv
    exact hv
  have ht := (SmoothIntegralPointDivisibility.matrix_range_iff_points W hd v).mp hvW
  rw [← L.submoduleBasisMatrix_range M b]
  change ∃ w : Fin n → S, W.map (algebraMap A S) *ᵥ w = p.matrix *ᵥ v
  apply SmoothIntegralPointDivisibility.matrix_range_of_points W hd
  intro O _ _ _ _ _ g
  let vO : Fin n → O := fun k => g (v k)
  have hvO : vO ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) M) := by
    rw [← L.submoduleBasisMatrix_range M b]
    exact ht O g
  have ho := h O (NaiveOrthogonal.Point.map L.gram g p) vO hvO
  rw [← L.submoduleBasisMatrix_range M b] at ho
  obtain ⟨w, hw⟩ := ho
  refine ⟨w, ?_⟩
  apply _root_.funext
  intro k
  exact (congrFun hw k).trans (g.toRingHom.map_mulVec p.matrix v k).symm

/-- Both matrices preserve same B_i tensor image over every smooth algebra, using basis and derived receiving isometries. -/
theorem smoothPoint_preserves_norm_image (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (v : Fin n → S)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.normLattice D.uniformizer i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.normLattice D.uniformizer i)) ∧
    p.inverse *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.normLattice D.uniformizer i)) := by
  have h := L.smoothPoint_preserves_basis_image D (S := S) (L.normLattice D.uniformizer i)
    (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
    (fun O _ _ _ _ _ => L.localEtalePoint_preserves_norm_image D (O := O) i)
  exact ⟨h p v hv, h p⁻¹ v hv⟩

/-- Both matrices preserve same ambient Z_i tensor image. The full
quadratic/polar kernel and all indices are retained, without saturation. -/
theorem smoothPoint_preserves_kernel_image (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (v : Fin n → S)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.quadraticKernelAmbient D i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.quadraticKernelAmbient D i)) ∧
    p.inverse *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) (L.quadraticKernelAmbient D i)) := by
  have h := L.smoothPoint_preserves_basis_image D (S := S) (L.quadraticKernelAmbient D i)
    (L.quadraticKernelAmbientBasis D i)
    (fun O _ _ _ _ _ => L.localEtalePoint_preserves_kernel_image D (O := O) i)
  exact ⟨h p v hv, h p⁻¹ v hv⟩

/-- B_i tensor automorphism over every smooth algebra, with all
preservation inputs derived from points and exact unramified images. -/
def smoothPointNormTensorEquiv (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    S ⊗[A] L.normLattice D.uniformizer i ≃ₗ[S] S ⊗[A] L.normLattice D.uniformizer i :=
  L.tensorImagePointEquiv _ p (L.smoothPoint_preserves_norm_image D i p)

/-- Ambient Z_i tensor automorphism, retaining both full matrix values. -/
def smoothPointKernelTensorEquiv (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    S ⊗[A] L.quadraticKernelAmbient D i ≃ₗ[S] S ⊗[A] L.quadraticKernelAmbient D i :=
  L.tensorImagePointEquiv _ p (L.smoothPoint_preserves_kernel_image D i p)

theorem smoothPointNormTensorEquiv_coordinates (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    L.scalarSubmoduleMap _ (L.smoothPointNormTensorEquiv D i p w) = p.matrix *ᵥ L.scalarSubmoduleMap _ w ∧
    L.scalarSubmoduleMap _ ((L.smoothPointNormTensorEquiv D i p).symm w) = p.inverse *ᵥ L.scalarSubmoduleMap _ w :=
  L.tensorImagePointEquiv_coordinates _ p _ w

theorem smoothPointKernelTensorEquiv_coordinates (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.quadraticKernelAmbient D i) :
    L.scalarSubmoduleMap _ (L.smoothPointKernelTensorEquiv D i p w) = p.matrix *ᵥ L.scalarSubmoduleMap _ w ∧
    L.scalarSubmoduleMap _ ((L.smoothPointKernelTensorEquiv D i p).symm w) = p.inverse *ᵥ L.scalarSubmoduleMap _ w :=
  L.tensorImagePointEquiv_coordinates _ p _ w

/-- Whole tensor inclusion intertwines the norm action with the same
h-isometry on the ambient tensor lattice. -/
theorem smoothPointNormTensorEquiv_inclusion (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormInclusion D.uniformizer i (L.smoothPointNormTensorEquiv D i p w) =
      NaiveOrthogonal.linearEquiv L.gram (L.tensorBasis (T := S)) p
        (L.tensorNormInclusion D.uniformizer i w) := by
  apply L.scalarCoordinates.injective
  have hc (x : S ⊗[A] (Fin n → A)) :
      L.scalarCoordinates (NaiveOrthogonal.linearEquiv L.gram (L.tensorBasis (T := S)) p x) =
        p.matrix *ᵥ L.scalarCoordinates x := by
    have hb (y : S ⊗[A] (Fin n → A)) :
        L.scalarCoordinates y = (L.tensorBasis (T := S)).equivFun y := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul s v =>
        ext k
        simp [scalarCoordinates_tmul, tensorBasis, Basis.equivFun_apply,
          Basis.baseChange_repr_tmul, Pi.basisFun_repr, Algebra.smul_def, mul_comm]
    rw [hb, hb]
    change (L.tensorBasis (T := S)).equivFun
      ((L.tensorBasis (T := S)).equivFun.symm
        (p.matrix *ᵥ (L.tensorBasis (T := S)).equivFun x)) = _
    exact (L.tensorBasis (T := S)).equivFun.apply_symm_apply _
  rw [hc]
  exact (L.smoothPointNormTensorEquiv_coordinates D i p w).1

/-- The entire normalized quadratic polynomial is preserved. Only the
regular base scalar 2*pi^i cancels on the smooth algebra; two is never inverted. -/
theorem smoothPointNormTensorEquiv_quadratic (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.smoothPointNormTensorEquiv D i p w) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  have he := NaiveOrthogonal.linearEquiv_preserves L.gram (L.tensorBasis (T := S))
    (L.tensorPairing (T := S)) L.tensorPairing_matrix p
    (L.tensorNormInclusion D.uniformizer i w) (L.tensorNormInclusion D.uniformizer i w)
  rw [← L.smoothPointNormTensorEquiv_inclusion D i p w,
    L.tensorNormInclusion_self, L.tensorNormInclusion_self] at he
  have hd : (2 * D.uniformizer ^ i : A) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
  have hr : IsSMulRegular S (2 * D.uniformizer ^ i) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hd)
  apply hr
  simpa only [Algebra.smul_def, map_mul, map_ofNat, mul_assoc] using he

/-- Isometry of the same normalized norm tensor form. -/
def smoothPointNormTensorIsometry (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    (L.tensorNormalizedQuadratic (T := S) D.uniformizer i D.uniformizer_irreducible.ne_zero).IsometryEquiv
      (L.tensorNormalizedQuadratic (T := S) D.uniformizer i D.uniformizer_irreducible.ne_zero) where
  toLinearEquiv := L.smoothPointNormTensorEquiv D i p
  map_app' := L.smoothPointNormTensorEquiv_quadratic D i p

end LocalDensityMass.BasedLattice
