import LocalDensityMass.Foundations.Unipotence.AffineVerschiebungNaturality
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! Witt comultiplication and its canonical diagonal obstruction.
Only the BASE is perfect of characteristic two. No reducedness, exponent,
smoothness or point-detection hypothesis on the coordinate algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.WittTwo
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
section Integral
variable (k : Type u) [CommRing k]
local instance diagonalWittGroup : GrpObj (object k) := groupObject k
local instance diagonalGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- Both universal tensor points recover the whole integral second
coordinate law, before any characteristic-two specialization. -/
theorem comul_second : comultiplication (A := k) (Ring k) (coordinate k 1) =
    (coordinate k 1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] coordinate k 1) -
      coordinate k 0 ⊗ₜ[k] coordinate k 0 := by
  let R := Ring k
  let T := R ⊗[k] R
  let p : affine (A := k) T ⟶ object k := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) T ⟶ object k := affineMap Algebra.TensorProduct.includeRight
  have he := congrArg Point.second ((schemePointsMulEquiv k (affine (A := k) T)).map_mul p q)
  change (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) (p*q)) (coordinate k 1) =
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) p) (coordinate k 1) +
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) q) (coordinate k 1) -
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) p) (coordinate k 0) *
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) q) (coordinate k 0) at he
  have hm : p*q = affineMap (comultiplication (A := k) R) :=
    (affineMap_coordinates R (p*q)).symm
  rw [hm] at he
  dsimp only [p,q] at he
  simp only [AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap,AlgHom.comp_apply] at he
  let γ := NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)
  change γ (comultiplication (A := k) R (coordinate k 1)) =
    γ (coordinate k 1 ⊗ₜ[k] 1) + γ (1 ⊗ₜ[k] coordinate k 1) -
    γ (coordinate k 0 ⊗ₜ[k] 1) * γ (1 ⊗ₜ[k] coordinate k 0) at he
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  change γ (comultiplication (A := k) R (coordinate k 1)) =
    γ ((coordinate k 1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] coordinate k 1) - coordinate k 0 ⊗ₜ[k] coordinate k 0)
  rw [map_sub,map_add]
  have hp : γ (coordinate k 0 ⊗ₜ[k] coordinate k 0) =
      γ (coordinate k 0 ⊗ₜ[k] 1) * γ (1 ⊗ₜ[k] coordinate k 0) := by
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [hp]
  exact he

theorem counit_second : counit (A := k) (Ring k) (coordinate k 1) = 0 := by
  have he := congrArg Point.second ((schemePointsMulEquiv k (affine (A := k) k)).map_one)
  change (NaiveOrthogonal.affineOverHomEquiv (Ring k) (affine (A := k) k) 1) (coordinate k 1) = 0 at he
  have h1 : (1 : affine (A := k) k ⟶ object k) = affineMap (counit (A := k) (Ring k)) :=
    (affineMap_coordinates (Ring k) 1).symm
  rw [h1,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap] at he
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) k
  simpa only [AlgHom.comp_apply,map_zero] using he

end Integral
section Field
variable (k : Type u) [Field k] [CharP k 2] [PerfectRing k 2]
local instance diagonalWittFieldGroup : GrpObj (object k) := groupObject k
local instance diagonalGaFieldGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance diagonalWittComm : IsCommMonObj (object k) := isCommMonObj k

/-- The canonical Verschiebung value is the entire first coordinate;
no ghost-coordinate injection or receiving reducedness is used. -/
theorem diagonal_second : AffineVerschiebungNaturality.value (k := k) (Ring k) (coordinate k 1) =
    coordinate k 0 := by
  unfold AffineVerschiebungNaturality.value
  rw [comul_second]
  have hn : -(coordinate k 0 ⊗ₜ[k] coordinate k 0) =
      coordinate k 0 ⊗ₜ[k] coordinate k 0 := by
    apply (neg_eq_iff_add_eq_zero).mpr
    rw [← two_mul,two_zero k (Ring k ⊗[k] Ring k),zero_mul]
  rw [sub_eq_add_neg,hn,SymmetricTensorDiagonal.diagonal_add _ _ (by simp [add_comm]) (by simp),
    SymmetricTensorDiagonal.diagonal_trace,SymmetricTensorDiagonal.diagonal_tmul,zero_add]

variable {S : Type u} [CommRing S] [Algebra k S] [GrpObj (affine (A := k) S)]

/-- Zero canonical V on the source kills the whole Witt first coordinate.
The source may be nonreduced, non-smooth and disconnected. -/
theorem first_coordinate_zero_of_diagonal
    (hV : ∀ s : S, AffineVerschiebungNaturality.value (k := k) S s =
      algebraMap k S ((frobeniusEquiv k 2).symm (counit (A := k) S s)))
    (f : affine (A := k) S ⟶ object k) [IsMonHom f] :
    coordinates (Ring k) f (coordinate k 0) = 0 := by
  let θ := coordinates (Ring k) f
  letI : IsMonHom (affineMap θ) := by
    dsimp only [θ]
    rw [affineMap_coordinates]
    infer_instance
  have hn := AffineVerschiebungNaturality.value_natural (Ring k) θ (coordinate k 1)
  rw [diagonal_second,hV] at hn
  have hc := AlgHom.congr_fun (AffineVerschiebungNaturality.counit_natural (Ring k) θ) (coordinate k 1)
  change counit (A := k) S (θ (coordinate k 1)) = _ at hc
  rw [counit_second] at hc
  rw [hc,map_zero,map_zero] at hn
  exact hn

theorem first_zero_of_diagonal
    (hV : ∀ s : S, AffineVerschiebungNaturality.value (k := k) S s =
      algebraMap k S ((frobeniusEquiv k 2).symm (counit (A := k) S s)))
    (f : affine (A := k) S ⟶ object k) [IsMonHom f] :
    (schemePointsMulEquiv k (affine (A := k) S) f).first = 0 := by
  have hz := first_coordinate_zero_of_diagonal k hV f
  rw [← affineMap_coordinates (Ring k) f]
  change (NaiveOrthogonal.affineOverHomEquiv (Ring k) (affine (A := k) S)
    (affineMap (coordinates (Ring k) f))) (coordinate k 0) = 0
  rw [AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
  simpa only [AlgHom.comp_apply,hz,map_zero]

/-- Unique Ga group factor, with no reduced-source cancellation. -/
theorem factor_of_diagonal
    (hV : ∀ s : S, AffineVerschiebungNaturality.value (k := k) S s =
      algebraMap k S ((frobeniusEquiv k 2).symm (counit (A := k) S s)))
    (f : affine (A := k) S ⟶ object k) [IsMonHom f] :
    ∃! g : affine (A := k) S ⟶ AdditiveGroupScheme.object k,
      IsMonHom g ∧ g ≫ inclusion k = f := by
  have hz := first_zero_of_diagonal k hV f
  refine ⟨lift k _ f,⟨lift_isMonHom k _ f hz,(lift_triangle_iff k _ f).mpr hz⟩,?_⟩
  intro g hg
  exact lift_unique k _ f hz g hg.2

end Field
end LocalDensityMass.WittTwo
