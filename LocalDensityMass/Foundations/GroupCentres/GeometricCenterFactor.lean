import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup
import LocalDensityMass.Foundations.GroupSchemes.GroupCommutatorFamily
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Reduced coordinate detection constructs the whole centre factor from
geometric commutation. The centre and receiving tests need not be reduced. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.GeometricCenterFactor
universe u
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  {T R : Type u} [CommRing T] [Algebra k T] [CommRing R] [Algebra k R]

/-- The first-factor point leaves the whole second algebra. -/
def contract (p : T →ₐ[k] k) : T ⊗[k] R →ₐ[k] R :=
  (Algebra.TensorProduct.lid k R).toAlgHom.comp
    (Algebra.TensorProduct.map p (AlgHom.id k R))

@[simp] theorem contract_tmul (p : T →ₐ[k] k) (t : T) (r : R) :
    contract p (t ⊗ₜ[k] r) = p t • r := by
  simp [contract,Algebra.smul_def]

/-- Both geometric point projections evaluate the same entire tensor. -/
theorem contract_evaluate (p : T →ₐ[k] k) (q : R →ₐ[k] k) (z : T ⊗[k] R) :
    q (contract p z) = Algebra.TensorProduct.productMap p q z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul t r => simp [Algebra.smul_def]

/-- Every right linear slice commutes with first-point contraction. -/
theorem slice_contract (p : T →ₐ[k] k) (ell : R →ₗ[k] k) (z : T ⊗[k] R) :
    p (slice ell z) = ell (contract p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul t r => simp [mul_comm]

/-- Separate reducedness of the two algebras detects every
mixed coefficient. No tensor-reducedness certificate is received. -/
theorem tensor_eq_zero_of_pairs [Algebra.FiniteType k T] [Algebra.FiniteType k R]
    [IsReduced T] [IsReduced R] (z : T ⊗[k] R)
    (hz : ∀ (p : T →ₐ[k] k) (q : R →ₐ[k] k),
      Algebra.TensorProduct.productMap p q z = 0) : z = 0 := by
  have hc (p : T →ₐ[k] k) : contract p z = 0 := by
    apply IsNilpotent.eq_zero
    apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
    intro q
    rw [contract_evaluate]
    exact hz p q
  apply AffineGroupCenter.tensor_eq_zero_of_slices
  intro ell
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
  intro p
  rw [slice_contract,hc,map_zero]

variable [GrpObj (affine (A := k) R)]
  [Algebra.FiniteType k T] [Algebra.FiniteType k R] [IsReduced T] [IsReduced R]

/-- Geometric commutation annihilates the entire centre ideal;
no all-algebra centrality or supplied centre factor is an input. -/
theorem ideal_le_ker (f : R →ₐ[k] T)
    (h : ∀ (p : T →ₐ[k] k) (q : R →ₐ[k] k),
      Commute (affineMap (p.comp f)) (affineMap q)) :
    AffineGroupCenter.ideal (k := k) R ≤ RingHom.ker f := by
  rw [AffineGroupCenter.ideal_le_ker_iff]
  intro r
  apply tensor_eq_zero_of_pairs
  intro p q
  have he := congrArg (fun z => coordinates R z r) (h p q).eq
  rw [coordinates_mul,coordinates_mul,coordinates_affineMap,coordinates_affineMap] at he
  rw [AffineGroupCenter.evaluation_map,AffineGroupCenter.defect,map_sub,
    AffineGroupCenter.evaluation_swap]
  exact sub_eq_zero.mpr he

/-- The closed quotient factor obtained from geometric commutation. -/
def factor (f : R →ₐ[k] T)
    (h : ∀ (p : T →ₐ[k] k) (q : R →ₐ[k] k),
      Commute (affineMap (p.comp f)) (affineMap q)) :
    affine (A := k) T ⟶ AffineGroupCenter.object (k := k) R :=
  affineMap (AffineGroupCenter.lift f (ideal_le_ker f h))

theorem factor_comp (f : R →ₐ[k] T)
    (h : ∀ (p : T →ₐ[k] k) (q : R →ₐ[k] k),
      Commute (affineMap (p.comp f)) (affineMap q)) :
    factor f h ≫ AffineGroupCenter.inclusion (k := k) R = affineMap f := by
  rw [factor,AffineGroupCenter.inclusion,← affineMap_comp,AffineGroupCenter.lift_comp]

variable (R)
omit [Algebra.FiniteType k T] [IsReduced T] in
/-- The commutator family satisfies every centre equation
when its geometric commutators commute with every geometric point. -/
theorem family_ideal
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    AffineGroupCenter.ideal (k := k) R ≤ RingHom.ker
      (coordinates R (GroupCommutatorFamily.family (affine (A := k) R) a)) := by
  apply ideal_le_ker
  intro p q
  have hp : affineMap (p.comp (coordinates R
      (GroupCommutatorFamily.family (affine (A := k) R) a))) =
      affineMap p ≫ GroupCommutatorFamily.family (affine (A := k) R) a := by
    rw [affineMap_comp,affineMap_coordinates]
  rw [hp,GroupCommutatorFamily.family_point]
  exact h (affineMap p) (affineMap q)

omit [Algebra.FiniteType k T] [IsReduced T] in
/-- Whole closed centre factor of the same commutator family. -/
def familyFactor
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    affine (A := k) R ⟶ AffineGroupCenter.object (k := k) R :=
  affineMap (AffineGroupCenter.lift (coordinates R
    (GroupCommutatorFamily.family (affine (A := k) R) a)) (family_ideal R a h))

omit [Algebra.FiniteType k T] [IsReduced T] in
theorem familyFactor_comp
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    familyFactor R a h ≫ AffineGroupCenter.inclusion (k := k) R =
      GroupCommutatorFamily.family (affine (A := k) R) a := by
  rw [familyFactor,AffineGroupCenter.inclusion,← affineMap_comp,
    AffineGroupCenter.lift_comp,affineMap_coordinates]

omit [Algebra.FiniteType k T] [IsReduced T] in
/-- The factor has its categorical unit anchor. The centre
retains its entire possibly nonreduced group structure. -/
theorem familyFactor_unit
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    letI := AffineGroupCenter.groupObject (k := k) R
    η[affine (A := k) R] ≫ familyFactor R a h = 1 := by
  letI := AffineGroupCenter.groupObject (k := k) R
  letI := AffineGroupCenter.inclusion_isMonHom (k := k) R
  letI := AffineGroupCenter.inclusion_closed (k := k) R
  letI : Mono (AffineGroupCenter.inclusion (k := k) R) := Over.mono_of_mono_left _
  apply (cancel_mono (AffineGroupCenter.inclusion (k := k) R)).mp
  rw [Category.assoc,familyFactor_comp,MonObj.one_comp,GroupCommutatorFamily.family_unit]

omit [Algebra.FiniteType k T] [IsReduced T] in
/-- Geometric second-centrality now gives universal centrality on
all scheme tests and after every further map,including infinitesimal tests. -/
theorem family_universallyCentral
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q)
    (X Y : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (b : Y ⟶ X) (q : Y ⟶ affine (A := k) R) :
    Commute (b ≫ (p ≫ GroupCommutatorFamily.family (affine (A := k) R) a)) q := by
  have hc := AffineGroupCenter.inclusion_universallyCentral R X
    (p ≫ familyFactor R a h) Y b q
  simpa only [Category.assoc,familyFactor_comp] using hc

end LocalDensityMass.GeometricCenterFactor
