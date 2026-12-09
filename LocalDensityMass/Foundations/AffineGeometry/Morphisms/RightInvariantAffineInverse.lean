import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineQuotient
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Normality descends inversion to the same right-invariant
algebra. Multiplication and the quotient representability comparison remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)

include hN

/-- All-test normality turns left cosets into right cosets. -/
theorem projection_left_coset (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) (h : X ⟶ H) :
    ((h ≫ j) * g) ≫ projection j = g ≫ projection j := by
  obtain ⟨v, hv⟩ := (hN X).conj_mem (h ≫ j) ⟨h, rfl⟩ g⁻¹
  change v ≫ j = g⁻¹ * (h ≫ j) * (g⁻¹)⁻¹ at hv
  have he : (h ≫ j) * g = g * (v ≫ j) := by rw [hv]; group
  rw [he]
  exact projection_right_coset j X g v

/-- The entire joint LEFT translation has the same invariant projection. -/
theorem projection_left_invariant :
    ((snd G H ≫ j) * fst G H) ≫ projection j = fst G H ≫ projection j :=
  projection_left_coset j hN (G ⊗ H) (fst G H) (snd G H)

/-- All invariant coefficients satisfy the entire left translation
square in the true product global algebra, not only at geometric points. -/
theorem left_invariant_coordinates :
    (NaiveOrthogonal.globalPullback ((snd G H ≫ j) * fst G H)).comp (invariants j).val =
      (NaiveOrthogonal.globalPullback (fst G H)).comp (invariants j).val := by
  have h := congrArg (fun f => NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H) f)
    (projection_left_invariant j hN)
  calc
    (NaiveOrthogonal.globalPullback ((snd G H ≫ j) * fst G H)).comp (invariants j).val =
        (NaiveOrthogonal.globalPullback ((snd G H ≫ j) * fst G H)).comp
          (NaiveOrthogonal.affineOverHomEquiv (invariants j) G (projection j)) :=
      congrArg (fun f => (NaiveOrthogonal.globalPullback ((snd G H ≫ j) * fst G H)).comp f)
        (projection_coordinates j).symm
    _ = NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H)
        (((snd G H ≫ j) * fst G H) ≫ projection j) :=
      (NaiveOrthogonal.affineOverHomEquiv_comp _ _ _).symm
    _ = NaiveOrthogonal.affineOverHomEquiv (invariants j) (G ⊗ H) (fst G H ≫ projection j) := h
    _ = (NaiveOrthogonal.globalPullback (fst G H)).comp
        (NaiveOrthogonal.affineOverHomEquiv (invariants j) G (projection j)) :=
      NaiveOrthogonal.affineOverHomEquiv_comp _ _ _
    _ = (NaiveOrthogonal.globalPullback (fst G H)).comp (invariants j).val :=
      congrArg (fun f => (NaiveOrthogonal.globalPullback (fst G H)).comp f) (projection_coordinates j)

/-- Inversion preserves the right-coset equation on every scheme test. -/
theorem projection_inverse_coset (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) (h : X ⟶ H) :
    (g * (h ≫ j))⁻¹ ≫ projection j = g⁻¹ ≫ projection j := by
  rw [mul_inv_rev, ← GrpObj.inv_comp]
  exact projection_left_coset j hN X g⁻¹ h⁻¹

/-- The whole ambient inversion followed by projection is right-invariant. -/
theorem inverse_invariant : action j ≫ ((𝟙 G)⁻¹ ≫ projection j) =
    fst G H ≫ ((𝟙 G)⁻¹ ≫ projection j) := by
  rw [← Category.assoc, ← Category.assoc, GrpObj.comp_inv, GrpObj.comp_inv,
    Category.comp_id, Category.comp_id]
  exact projection_inverse_coset j hN (G ⊗ H) (fst G H) (snd G H)

/-- Entire inverse algebra map of the same invariant subalgebra. -/
def inverseAlgebra : invariants j →ₐ[k] invariants j :=
  factorAlgebra j ((𝟙 G)⁻¹ ≫ projection j) (inverse_invariant j hN)

/-- All coefficients commute with the ambient inverse. -/
theorem inverseAlgebra_coordinates :
    (invariants j).val.comp (inverseAlgebra j hN) =
      (NaiveOrthogonal.globalPullback ((𝟙 G)⁻¹)).comp (invariants j).val := by
  calc
    (invariants j).val.comp (inverseAlgebra j hN) =
        NaiveOrthogonal.affineOverHomEquiv (invariants j) G ((𝟙 G)⁻¹ ≫ projection j) :=
      factorAlgebra_coordinates j _ (inverse_invariant j hN)
    _ = (NaiveOrthogonal.globalPullback ((𝟙 G)⁻¹)).comp
        (NaiveOrthogonal.affineOverHomEquiv (invariants j) G (projection j)) :=
      NaiveOrthogonal.affineOverHomEquiv_comp _ _ _
    _ = (NaiveOrthogonal.globalPullback ((𝟙 G)⁻¹)).comp (invariants j).val :=
      congrArg (fun f => (NaiveOrthogonal.globalPullback ((𝟙 G)⁻¹)).comp f) (projection_coordinates j)

/-- Inversion of Spec(B), constructed from the entire inverse algebra. -/
def inverse : object j ⟶ object j := AffineEtaleReduction.affineMap (inverseAlgebra j hN)

theorem inverse_triangle : projection j ≫ inverse j hN = (𝟙 G)⁻¹ ≫ projection j :=
  factor_triangle j _ (inverse_invariant j hN)

/-- The descended map is genuinely involutive on the whole affine scheme. -/
theorem inverse_square : inverse j hN ≫ inverse j hN = 𝟙 (object j) := by
  apply precomposition_injective j
  have hi : (𝟙 G)⁻¹ ≫ (𝟙 G)⁻¹ = 𝟙 G := by
    rw [GrpObj.comp_inv,Category.comp_id,inv_inv]
  calc
    projection j ≫ (inverse j hN ≫ inverse j hN) =
        (projection j ≫ inverse j hN) ≫ inverse j hN := (Category.assoc _ _ _).symm
    _ = ((𝟙 G)⁻¹ ≫ projection j) ≫ inverse j hN :=
      congrArg (fun f => f ≫ inverse j hN) (inverse_triangle j hN)
    _ = (𝟙 G)⁻¹ ≫ (projection j ≫ inverse j hN) := Category.assoc _ _ _
    _ = (𝟙 G)⁻¹ ≫ ((𝟙 G)⁻¹ ≫ projection j) :=
      congrArg (fun f => (𝟙 G)⁻¹ ≫ f) (inverse_triangle j hN)
    _ = ((𝟙 G)⁻¹ ≫ (𝟙 G)⁻¹) ≫ projection j := (Category.assoc _ _ _).symm
    _ = (𝟙 G) ≫ projection j := congrArg (fun f => f ≫ projection j) hi
    _ = projection j := Category.id_comp _
    _ = projection j ≫ 𝟙 (object j) := (Category.comp_id _).symm

/-- The inverse-algebra map is genuinely involutive, including nilpotents. -/
theorem inverseAlgebra_square : (inverseAlgebra j hN).comp (inverseAlgebra j hN) =
    AlgHom.id k (invariants j) := by
  apply (AffineEtaleReduction.coordinatesEquiv (invariants j)).symm.injective
  change AffineEtaleReduction.affineMap ((inverseAlgebra j hN).comp (inverseAlgebra j hN)) =
    AffineEtaleReduction.affineMap (AlgHom.id k (invariants j))
  rw [AffineEtaleReduction.affineMap_comp, show
    AffineEtaleReduction.affineMap (AlgHom.id k (invariants j)) = 𝟙 (object j) from by
      apply Over.OverMorphism.ext
      exact Spec.map_id _]
  exact inverse_square j hN

omit hN [GrpObj H] [IsMonHom j] in
/-- The identity gives an basepoint of Spec(B), without
assuming a group structure on this affine candidate. -/
def unit : AffineEtaleReduction.affine (A := k) k ⟶ object j :=
  (1 : AffineEtaleReduction.affine (A := k) k ⟶ G) ≫ projection j

omit hN [GrpObj H] [IsMonHom j] in
/-- Base-field counit coefficients of the constructed basepoint. -/
def unitAlgebra : invariants j →ₐ[k] k :=
  AffineEtaleReduction.coordinates (invariants j) (unit j)

omit hN [GrpObj H] [IsMonHom j] in
theorem unitAlgebra_scheme : AffineEtaleReduction.affineMap (unitAlgebra j) = unit j :=
  AffineEtaleReduction.affineMap_coordinates _ _

/-- The whole inverse fixes the basepoint. -/
theorem unit_inverse : unit j ≫ inverse j hN = unit j := by
  rw [unit, Category.assoc, inverse_triangle, ← Category.assoc,
    GrpObj.comp_inv, Category.comp_id, inv_one]

/-- The unit and inverse algebra maps satisfy the entire counit-inverse law. -/
theorem unitAlgebra_inverse : (unitAlgebra j).comp (inverseAlgebra j hN) = unitAlgebra j := by
  apply (AffineEtaleReduction.coordinatesEquiv (invariants j)).symm.injective
  change AffineEtaleReduction.affineMap ((unitAlgebra j).comp (inverseAlgebra j hN)) =
    AffineEtaleReduction.affineMap (unitAlgebra j)
  rw [AffineEtaleReduction.affineMap_comp, unitAlgebra_scheme]
  exact unit_inverse j hN

end LocalDensityMass.RightInvariantAffine
