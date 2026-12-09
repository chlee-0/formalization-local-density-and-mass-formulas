import LocalDensityMass.Foundations.HopfAlgebras.CocommutativeComoduleLine
import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction
import LocalDensityMass.Foundations.HopfAlgebras.AffineCocommutativeCoalgebra
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness

/-! The commutative representation case used in Milne16.30. The scheme representation derives its whole character line. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)
local instance ownCoordinateGroup : GrpObj (affine (A := k) (coordinateRing E)) :=
  AffineFieldFlat.coordinateGroup E
local instance ownCoordinateIsoHom : IsMonHom (ComponentAffine.globalIso E).hom :=
  CategoryTheory.isMonHom_ofIso _
local instance ownCoordinateIsoInv : IsMonHom (ComponentAffine.globalIso E).inv :=
  CategoryTheory.instIsMonHomInvOfHom _

local instance commutativeLineGL : GrpObj (Unitriangular.glObject k n) :=
  NaiveOrthogonal.groupObject 0

/-- The representation in its Gamma--Spec coordinates. -/
def gammaPullbackRepresentation : Representation (affine (A := k) (coordinateRing E)) b :=
  ⟨(ComponentAffine.globalIso E).inv ≫ r.morphism,CategoryTheory.instIsMonHomComp _ _⟩

/-- Operators and coordinate operators agree on every scalar algebra. -/
theorem gammaPullbackRepresentation_operators
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) (coordinateRing E)) :
    operators _ b (gammaPullbackRepresentation E b r) T p =
      operators E b r T (p ≫ (ComponentAffine.globalIso E).inv) := by
  change (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
    ((NaiveOrthogonal.affinePointsMulEquiv 0 T
      (p ≫ ((ComponentAffine.globalIso E).inv ≫ r.morphism))).matrix) =
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
    ((NaiveOrthogonal.affinePointsMulEquiv 0 T
      ((p ≫ (ComponentAffine.globalIso E).inv) ≫ r.morphism)).matrix)
  exact congrArg (fun z : affine (A := k) T ⟶ Unitriangular.glObject k n =>
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
      ((NaiveOrthogonal.affinePointsMulEquiv 0 T z).matrix))
    (Category.assoc p (ComponentAffine.globalIso E).inv r.morphism).symm

/-- The entire coordinate coaction is the universal coaction. -/
theorem gammaPullbackRepresentation_coaction :
    nativeCoaction (coordinateRing E) b (gammaPullbackRepresentation E b r) = coaction E b r := by
  ext v
  have h := nativeCoaction_evaluate (coordinateRing E) b (gammaPullbackRepresentation E b r)
    (AlgHom.id k (coordinateRing E)) v
  have hi : affineMap (AlgHom.id k (coordinateRing E)) = 𝟙 (affine (A := k) (coordinateRing E)) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [hi,gammaPullbackRepresentation_operators,Category.id_comp] at h
  apply (TensorProduct.comm k V (coordinateRing E)).injective
  simpa [coaction,universalPoint] using h

/-- A whole group-like coordinate yields a character on every scalar
point group. The Gamma--Spec triangle is retained. -/
def coordinatePointCharacter (a : coordinateRing E)
    (hΔ : comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a)
    (hε : counit (A := k) (coordinateRing E) a = 1)
    (T : Type u) [CommRing T] [Algebra k T] :
    (affine (A := k) T ⟶ E) →* T where
  toFun p := coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a
  map_one' := by
    rw [MonObj.one_comp,coordinates_one]
    change algebraMap k T (counit (A := k) (coordinateRing E) a) = 1
    rw [hε]
    simp
  map_mul' p q := by
    rw [MonObj.mul_comp,coordinates_mul]
    change (Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _))
      (comultiplication (A := k) (coordinateRing E) a) = _
    rw [hΔ]
    simp

/-- The scalar of the derived character is automatically a unit,including
zero/nonreduced receivers. No scalar-unit certificate is supplied. -/
theorem coordinatePointCharacter_isUnit (a : coordinateRing E)
    (hΔ : comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a)
    (hε : counit (A := k) (coordinateRing E) a = 1)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ E) :
    IsUnit (coordinatePointCharacter E a hΔ hε T p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨coordinatePointCharacter E a hΔ hε T p⁻¹,?_⟩
  rw [← map_mul,mul_inv_cancel,map_one]

variable [IsCommMonObj E]

/-- Commutativity on the scheme gives whole coordinate cocommutativity. -/
theorem commutative_coordinate_cocommutative (a : coordinateRing E) :
    TensorProduct.comm k (coordinateRing E) (coordinateRing E)
      (comultiplication (A := k) (coordinateRing E) a) =
      comultiplication (A := k) (coordinateRing E) a := by
  apply AffineCocommutativeCoalgebra.coordinate_cocommutativity_apply
  intro X p q
  apply (cancel_mono (ComponentAffine.globalIso E).inv).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]

/-- Base-field character line for every nonzero representation.
No Smooth/reduced/connected/finite-type group or eigenbasis premise is added. -/
theorem commutative_exists_character_line [IsAlgClosed k] [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing E, v ≠ 0 ∧ coaction E b r v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing E) a = 1 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  have hco := nativeCoaction_coassoc (coordinateRing E) b (gammaPullbackRepresentation E b r)
  have hcu := nativeCoaction_counit (coordinateRing E) b (gammaPullbackRepresentation E b r)
  rw [gammaPullbackRepresentation_coaction] at hco hcu
  exact CocommutativeComodule.exists_character_line
    (comultiplication (A := k) (coordinateRing E)).toLinearMap
    (commutative_coordinate_cocommutative E) (coaction E b r) hco
    (counit (A := k) (coordinateRing E)).toLinearMap hcu

omit [IsCommMonObj E] in
/-- A whole pure coaction evaluates to the represented
operator on every scalar algebra,including zero and nonreduced algebras. -/
theorem pure_coaction_evaluate (v : V) (a : coordinateRing E)
    (hv : coaction E b r v = v ⊗ₜ[k] a)
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ E) (c : T) :
    operators E b r T p (c ⊗ₜ[k] v) =
      (c * coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a) ⊗ₜ[k] v := by
  have h := coaction_evaluate E b r p v
  rw [hv] at h
  have h1 : operators E b r T p (1 ⊗ₜ[k] v) =
      coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a ⊗ₜ[k] v := by
    simpa using h.symm
  calc
    _ = c • operators E b r T p (1 ⊗ₜ[k] v) := by
      simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
        map_smul (operators E b r T p) c ((1 : T) ⊗ₜ[k] v)
    _ = _ := by rw [h1]; simp [TensorProduct.smul_tmul']

/-- Same vector/character and their full scalar action are OUTPUTS. -/
theorem commutative_exists_all_scalar_line [IsAlgClosed k] [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing E, v ≠ 0 ∧ coaction E b r v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing E) a = 1 ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (p : affine (A := k) T ⟶ E) (c : T),
        operators E b r T p (c ⊗ₜ[k] v) =
          (c * coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a) ⊗ₜ[k] v := by
  obtain ⟨v,a,hv,ha,hd,he⟩ := commutative_exists_character_line E b r
  exact ⟨v,a,hv,ha,hd,he,pure_coaction_evaluate E b r v a ha⟩
end LocalDensityMass.SchemeLinear
