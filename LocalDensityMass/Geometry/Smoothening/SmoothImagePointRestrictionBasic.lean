import LocalDensityMass.Foundations.LatticeTheory.NormImageTransport

/-! Image restriction constructors, with declarations and context. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [IsAdicComplete (maximalIdeal A) A]
variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Restriction of both matrices to a preserved unsaturated
image. The two inverse equations are retained, not supplied as group laws. -/
def imagePointEquiv (M : Submodule A (Fin n → A)) (p : NaiveOrthogonal.Point L.gram S)
    (hp : ∀ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M),
      p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M) ∧
      p.inverse *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M)) :
    LinearMap.range (L.scalarSubmoduleMap (O := S) M) ≃ₗ[S]
      LinearMap.range (L.scalarSubmoduleMap (O := S) M) where
  toFun v := ⟨p.matrix *ᵥ v.val, (hp v.val v.property).1⟩
  invFun v := ⟨p.inverse *ᵥ v.val, (hp v.val v.property).2⟩
  map_add' x y := by
    apply Subtype.ext
    change p.matrix *ᵥ (x.val + y.val) = p.matrix *ᵥ x.val + p.matrix *ᵥ y.val
    exact Matrix.mulVec_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    change p.matrix *ᵥ (a • x.val) = a • (p.matrix *ᵥ x.val)
    exact Matrix.mulVec_smul _ _ _
  left_inv x := by
    apply Subtype.ext
    change p.inverse *ᵥ (p.matrix *ᵥ x.val) = x.val
    rw [Matrix.mulVec_mulVec, p.inverse_mul, Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    change p.matrix *ᵥ (p.inverse *ᵥ x.val) = x.val
    rw [Matrix.mulVec_mulVec, p.mul_inverse, Matrix.one_mulVec]

/-- Flatness transports the image restriction to the tensor module, with no basis/model/cancellation hypothesis on receiving scalars. -/
def tensorImagePointEquiv (M : Submodule A (Fin n → A)) (p : NaiveOrthogonal.Point L.gram S)
    (hp : ∀ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M),
      p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M) ∧
      p.inverse *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M)) :
    S ⊗[A] M ≃ₗ[S] S ⊗[A] M := by
  letI : Module.Flat A S := Algebra.Smooth.flat A S
  let e := LinearEquiv.ofInjective (L.scalarSubmoduleMap (O := S) M)
    (L.scalarSubmoduleMap_injective M)
  exact e ≪≫ₗ L.imagePointEquiv M p hp ≪≫ₗ e.symm

omit [IsDiscreteValuationRing A] [CharZero A] [IsAdicComplete (maximalIdeal A) A] in
/-- Every full tensor vector retains both matrix values. -/
theorem tensorImagePointEquiv_coordinates (M : Submodule A (Fin n → A))
    (p : NaiveOrthogonal.Point L.gram S)
    (hp : ∀ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M),
      p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M) ∧
      p.inverse *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap (O := S) M))
    (w : S ⊗[A] M) :
    L.scalarSubmoduleMap M (L.tensorImagePointEquiv M p hp w) = p.matrix *ᵥ L.scalarSubmoduleMap M w ∧
    L.scalarSubmoduleMap M ((L.tensorImagePointEquiv M p hp).symm w) = p.inverse *ᵥ L.scalarSubmoduleMap M w := by
  letI : Module.Flat A S := Algebra.Smooth.flat A S
  let e := LinearEquiv.ofInjective (L.scalarSubmoduleMap (O := S) M)
    (L.scalarSubmoduleMap_injective M)
  constructor
  · change (e (e.symm (L.imagePointEquiv M p hp (e w)))).val = _
    rw [e.apply_symm_apply]
    rfl
  · change (e (e.symm ((L.imagePointEquiv M p hp).symm (e w)))).val = _
    rw [e.apply_symm_apply]
    rfl

end LocalDensityMass.BasedLattice
