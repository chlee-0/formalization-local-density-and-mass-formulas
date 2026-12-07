import LocalDensityMass.Foundations.FlatDescent.ScalarFiberPointGroup
import LocalDensityMass.Geometry.Components.RationalDescent.ScalarComponents

/-! Multiplicativity of same scalar component permutations and the
resulting Galois action on the retained finite component group.
No field-point group law or component-action certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Scalar automorphism of the geometric field-point group. -/
def scalarPointMulEquiv (m : ℕ) (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricGroupObject D m
    ComponentPointGroup.Points (L.geometricModelGroup D m) ≃*
      ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  letI := L.geometricGroupObject D m
  exact ScalarFiber.pointsScalarEquiv (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (scalarFieldIso σ) (scalarFieldIso_residue D σ)

/-- Same semilinear point map retains both scalar and integral projections. -/
theorem scalarPointMulEquiv_left (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    (L.scalarPointMulEquiv D m σ p).left =
      (scalarFieldIso σ).inv ≫ p.left ≫ (L.geometricScalarIso D m σ).hom :=
  ScalarFiber.pointsScalarEquiv_left (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (scalarFieldIso σ) (scalarFieldIso_residue D σ) p

/-- Every projected point follows the PREVIOUS component permutation.
Thus multiplication is derived for that same map, not a substituted action. -/
theorem scalarPointMulEquiv_projection (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.scalarComponentGroupEquiv D m σ (L.componentProjection D m p) =
      L.componentProjection D m (L.scalarPointMulEquiv D m σ p) := by
  apply (L.componentClassesEquiv D m).injective
  have hp := L.scalarPointMulEquiv_left D m σ p
  have hz : (scalarFieldIso σ).inv (closedPoint (AlgebraicClosure κ)) =
      closedPoint (AlgebraicClosure κ) := Subsingleton.elim _ _
  have hx := congrArg (fun f : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
    L.geometricFiber D m => f (closedPoint (AlgebraicClosure κ))) hp
  change (L.scalarPointMulEquiv D m σ p).left (closedPoint (AlgebraicClosure κ)) =
    (L.geometricScalarIso D m σ).hom
      (p.left ((scalarFieldIso σ).inv (closedPoint (AlgebraicClosure κ)))) at hx
  rw [hz] at hx
  have h1 := L.scalarComponentGroupEquiv_classes D m σ (L.componentProjection D m p)
  have h2 := congrArg (L.scalarComponentEquiv D m σ)
    (L.componentClassesEquiv_projection D m p)
  have h3 := L.scalarComponentEquiv_class D m σ
    (p.left (closedPoint (AlgebraicClosure κ)))
  have h4 := congrArg (L.geometricComponentClass D m) hx.symm
  have h5 := (L.componentClassesEquiv_projection D m (L.scalarPointMulEquiv D m σ p)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Entire scalar permutation preserves products. -/
theorem scalarComponentGroupEquiv_mul (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricGroupObject D m
    ∀ c c' : L.geometricComponentGroup D m,
    L.scalarComponentGroupEquiv D m σ (c * c') =
      L.scalarComponentGroupEquiv D m σ c * L.scalarComponentGroupEquiv D m σ c' := by
  letI := L.geometricGroupObject D m
  intro c c'
  refine Quotient.inductionOn₂ c c' ?_
  intro p q
  change L.scalarComponentGroupEquiv D m σ
    (L.componentProjection D m p * L.componentProjection D m q) =
      L.scalarComponentGroupEquiv D m σ (L.componentProjection D m p) *
        L.scalarComponentGroupEquiv D m σ (L.componentProjection D m q)
  rw [← map_mul, scalarPointMulEquiv_projection, map_mul,
    scalarPointMulEquiv_projection, scalarPointMulEquiv_projection, map_mul]

/-- True multiplicative automorphism retains the entire previous component Equiv. -/
def scalarComponentMulEquiv (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricGroupObject D m
    L.geometricComponentGroup D m ≃* L.geometricComponentGroup D m := by
  letI := L.geometricGroupObject D m
  exact {
    toEquiv := L.scalarComponentGroupEquiv D m σ
    map_mul' := L.scalarComponentGroupEquiv_mul D m σ }

/-- ALL old scalar component values are literally retained. -/
theorem scalarComponentMulEquiv_apply (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    L.scalarComponentMulEquiv D m σ c = L.scalarComponentGroupEquiv D m σ c := rfl

/-- Scalar convention retains identity on every component. -/
theorem scalarComponentMulEquiv_refl (m : ℕ) (c : L.geometricComponentGroup D m) :
    L.scalarComponentMulEquiv D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) c = c := by
  apply (L.componentClassesEquiv D m).injective
  rw [scalarComponentMulEquiv_apply, scalarComponentGroupEquiv_classes,
    scalarComponentEquiv_refl]

/-- Component group maps retain the proven contravariant scalar composition. -/
theorem scalarComponentMulEquiv_trans (m : ℕ)
    (σ τ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    L.scalarComponentMulEquiv D m (σ.trans τ) c =
      L.scalarComponentMulEquiv D m σ (L.scalarComponentMulEquiv D m τ c) := by
  apply (L.componentClassesEquiv D m).injective
  rw [scalarComponentMulEquiv_apply, scalarComponentGroupEquiv_classes,
    scalarComponentMulEquiv_apply, scalarComponentGroupEquiv_classes,
    scalarComponentMulEquiv_apply, scalarComponentGroupEquiv_classes,
    scalarComponentEquiv_trans]

/-- The conventional left Galois action uses the inverse of the scalar
convention. This definition does not hide an unproved group-action law. -/
def galoisComponentAction (m : ℕ) :
    letI := L.geometricGroupObject D m
    MulDistribMulAction (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (L.geometricComponentGroup D m) := by
  letI := L.geometricGroupObject D m
  exact {
    smul σ c := L.scalarComponentMulEquiv D m σ.symm c
    one_smul := fun c => L.scalarComponentMulEquiv_refl D m c
    mul_smul := fun σ τ c => by
      change L.scalarComponentMulEquiv D m ((τ.trans σ).symm) c =
        L.scalarComponentMulEquiv D m σ.symm (L.scalarComponentMulEquiv D m τ.symm c)
      have h : (τ.trans σ).symm = σ.symm.trans τ.symm := by
        ext x
        exact AlgEquiv.symm_trans_apply τ σ x
      rw [h, scalarComponentMulEquiv_trans]
    smul_one := fun σ => (L.scalarComponentMulEquiv D m σ.symm).map_one
    smul_mul := fun σ c c' => (L.scalarComponentMulEquiv D m σ.symm).map_mul c c' }

/-- The action keeps its precise old scalar-map orientation. -/
theorem galoisComponentAction_smul (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    σ • c = L.scalarComponentGroupEquiv D m σ.symm c := rfl

/-- Same retained chain maps are equivariant component group maps. -/
theorem galoisComponentAction_chain (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    letI := L.geometricGroupObject D m
    letI := L.geometricGroupObject D 0
    letI := L.galoisComponentAction D m
    letI := L.galoisComponentAction D 0
    L.componentChainMap D m (σ • c) = σ • L.componentChainMap D m c :=
  L.scalarComponentGroupEquiv_chain D m σ.symm c

/-- Q-power Frobenius of the same algebraic closure of finite residue κ.
Algebraicity derives bijectivity. No Frobenius automorphism certificate. -/
def residueFrobenius : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ :=
  FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ)

omit [CharP κ 2] in
/-- Every scalar is raised to q=card κ. No unramified size assumption. -/
theorem residueFrobenius_apply (x : AlgebraicClosure κ) :
    residueFrobenius x = x ^ Fintype.card κ := rfl

/-- Frobenius automorphism of same finite component group,
using the proven left Galois action convention. -/
def frobeniusComponentMulEquiv (m : ℕ) :
    letI := L.geometricGroupObject D m
    L.geometricComponentGroup D m ≃* L.geometricComponentGroup D m :=
  L.scalarComponentMulEquiv D m (residueFrobenius (κ := κ)).symm

/-- Frobenius value is exact proven Galois action, not a new map. -/
theorem frobeniusComponentMulEquiv_apply (m : ℕ) (c : L.geometricComponentGroup D m) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    L.frobeniusComponentMulEquiv D m c = residueFrobenius (κ := κ) • c := rfl

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Supported canonical reflected elements are fixed by the group action. -/
theorem galoisComponentAction_reflection (m j : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (hj : j ∈ L.residualIndices D) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    σ • L.reflectionComponentElement D m j hj = L.reflectionComponentElement D m j hj :=
  L.scalarComponentGroupEquiv_reflection D m j σ.symm hj

/-- The q-power Frobenius fixes the canonical reflection components. -/
theorem frobeniusComponentMulEquiv_reflection (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.frobeniusComponentMulEquiv D m (L.reflectionComponentElement D m j hj) =
      L.reflectionComponentElement D m j hj :=
  L.scalarComponentGroupEquiv_reflection D m j (residueFrobenius (κ := κ)).symm hj

end Reflections
end BasedLattice
end LocalDensityMass
