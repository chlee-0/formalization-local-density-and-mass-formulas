import LocalDensityMass.Foundations.HopfAlgebras.CoactionSubspaceBasic
import LocalDensityMass.Foundations.Representations.RationalQuotientRepresentation

/-! A whole-stable subspace carries a scheme group
representation. All scalar actions and inclusion triangles are derived. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalCoaction
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)
  (S : Submodule k V) (hS : CoactionInvariants.Stable δ S)
  {T : Type u} [CommRing T] [Algebra k T]

/-- Whole subtype tensors retain every receiving coefficient. -/
theorem evaluate_subspace (p : R →ₐ[k] T) (z : S ⊗[k] R) :
    evaluate p (CoactionInvariants.subspaceTensor S z) =
      AlgebraTensorModule.lTensor T T S.subtype (evaluate p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r => simp [evaluate,CoactionInvariants.subspaceTensor]

/-- Every scalar operator intertwines the entire subtype map. -/
theorem operator_subspace (p : R →ₐ[k] T) (z : T ⊗[k] S) :
    AlgebraTensorModule.lTensor T T S.subtype
      (operator (CoactionInvariants.subspace δ S hS) p z) =
      operator δ p (AlgebraTensorModule.lTensor T T S.subtype z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    simp only [AlgebraTensorModule.lTensor_tmul,operator,LinearMap.liftBaseChange_tmul,
      LinearMap.comp_apply,map_smul]
    rw [← evaluate_subspace,CoactionInvariants.subspace_intertwine]
    rfl
end LocalDensityMass.RationalCoaction

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)
  (S : Submodule k V) (hS : CoactionInvariants.Stable (coaction E b r) S)

/-- Subspace group actions;both group laws reflect through tensor injection. -/
def subspaceOperators (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →* Module.End T (T ⊗[k] S) where
  toFun p := RationalCoaction.operator (CoactionInvariants.subspace (coaction E b r) S hS)
    (AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom))
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := T) S.subtype S.subtype_injective
    change AlgebraTensorModule.lTensor T T S.subtype (RationalCoaction.operator _ _ z) =
      AlgebraTensorModule.lTensor T T S.subtype z
    rw [RationalCoaction.operator_subspace,← operators_whole_coaction,map_one]
    rfl
  map_mul' p q := by
    apply LinearMap.ext
    intro z
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := T) S.subtype S.subtype_injective
    change AlgebraTensorModule.lTensor T T S.subtype (RationalCoaction.operator _ _ z) =
      AlgebraTensorModule.lTensor T T S.subtype (RationalCoaction.operator _ _ (RationalCoaction.operator _ _ z))
    rw [RationalCoaction.operator_subspace,RationalCoaction.operator_subspace,
      RationalCoaction.operator_subspace,← operators_whole_coaction,← operators_whole_coaction,
      ← operators_whole_coaction,map_mul]
    rfl

/-- The inclusion intertwines every scalar operator. -/
theorem subspaceOperators_intertwine (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (z : T ⊗[k] S) :
    AlgebraTensorModule.lTensor T T S.subtype (subspaceOperators E b r S hS T p z) =
      operators E b r T p (AlgebraTensorModule.lTensor T T S.subtype z) := by
  rw [operators_whole_coaction]
  exact RationalCoaction.operator_subspace _ S hS _ z

/-- An ordinary basis coordinatizes the subrepresentation. -/
def subspaceRepresentation {d : ℕ} (c : Basis (Fin d) k S) : Representation E c :=
  RationalCoaction.representation E c (CoactionInvariants.subspace (coaction E b r) S hS)
    (subspaceOperators E b r S hS) (fun _ _ _ _ => rfl)

theorem subspaceRepresentation_operators {d : ℕ} (c : Basis (Fin d) k S)
    (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    operators E c (subspaceRepresentation E b r S hS c) T p = subspaceOperators E b r S hS T p :=
  RationalCoaction.representation_operators _ _ _ _ _ _ _

theorem subspaceRepresentation_coaction {d : ℕ} (c : Basis (Fin d) k S) :
    coaction E c (subspaceRepresentation E b r S hS c) =
      CoactionInvariants.subspace (coaction E b r) S hS :=
  RationalCoaction.representation_coaction _ _ _ _ _

/-- The whole coaction inclusion triangle for the same representation. -/
theorem subspaceRepresentation_intertwine {d : ℕ} (c : Basis (Fin d) k S) (v : S) :
    TensorProduct.map S.subtype LinearMap.id (coaction E c (subspaceRepresentation E b r S hS c) v) =
      coaction E b r v := by
  rw [subspaceRepresentation_coaction]
  exact CoactionInvariants.subspace_intertwine _ S hS v
end LocalDensityMass.SchemeLinear
