import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! The whole kernel of the power morphism on a commutative group scheme.
No smoothness, reducedness, or positive dimension of that kernel is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.CommutativePowerKernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsCommMonObj G] (n : ℕ)

/-- The power map is constructed from the multiplication of same G. -/
def power : G ⟶ G := (𝟙 G) ^ n

/-- Commutativity supplies both group-homomorphism diagrams of the power map. -/
theorem power_isMonHom : IsMonHom (power G n) := by
  constructor
  · rw [MonObj.one_eq_one]
    change 1 ≫ (𝟙 G) ^ n = 1
    rw [MonObj.comp_pow, Category.comp_id, one_pow]
  · rw [MonObj.mul_eq_mul]
    change (CartesianMonoidalCategory.fst G G * CartesianMonoidalCategory.snd G G) ≫
      (𝟙 G) ^ n = _
    rw [MonObj.comp_pow, Category.comp_id, mul_pow]
    rw [MonObj.comp_mul, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd]
    simp only [power, MonObj.comp_pow, Category.comp_id]

local instance ownPowerHom : IsMonHom (power G n) := power_isMonHom G n

/-- Scheme-theoretic unit pullback, retaining all infinitesimals. -/
def object : Over (NaiveOrthogonal.Base (A := k)) := GroupSchemeKernel.object (power G n)
def inclusion : object G n ⟶ G := GroupSchemeKernel.inclusion (power G n)
def groupObject : GrpObj (object G n) := GroupSchemeKernel.groupObject (power G n)
local instance ownKernelGroup : GrpObj (object G n) := groupObject G n

theorem inclusion_isMonHom : IsMonHom (inclusion G n) :=
  GroupSchemeKernel.inclusion_isMonHom (power G n)
theorem inclusion_closed : IsClosedImmersion (inclusion G n).left :=
  GroupSchemeKernel.inclusion_closed (power G n)

/-- The whole inclusion, not merely its field points, has unit power composite. -/
theorem inclusion_power : inclusion G n ≫ power G n = 1 :=
  GroupSchemeKernel.inclusion_identity (power G n)

/-- Finite-type affine kernel. No reduced or smooth kernel premise. -/
theorem geometry [IsAffine G.left] [LocallyOfFiniteType G.hom] :
    IsAffine (object G n).left ∧ LocallyOfFiniteType (object G n).hom :=
  GroupSchemeKernel.geometry (power G n)

/-- Group equivalence on every scheme test with the power kernel. -/
def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object G n) ≃* (GroupSchemeKernel.pointHom (power G n) X).ker :=
  GroupSchemeKernel.pointsMulEquiv (power G n) X

/-- Unique lift criterion, including nonaffine and nonreduced tests. -/
theorem existsUnique_lift (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃! q : X ⟶ object G n, q ≫ inclusion G n = p) ↔ p ^ n = 1 := by
  constructor
  · rintro ⟨q, rfl, _⟩
    have h := congrArg (fun f => q ≫ f) (inclusion_power G n)
    simpa only [Category.assoc, power, MonObj.comp_pow, Category.comp_id,
      MonObj.comp_one] using h
  · intro hp
    have h : GroupSchemeKernel.pointHom (power G n) X p = 1 := by
      change p ≫ (𝟙 G) ^ n = 1
      rw [MonObj.comp_pow, Category.comp_id, hp]
    let q := (pointsMulEquiv G n X).symm ⟨p, h⟩
    have hq : q ≫ inclusion G n = p :=
      congrArg Subtype.val ((pointsMulEquiv G n X).apply_symm_apply ⟨p, h⟩)
    refine ⟨q, hq, ?_⟩
    intro q' hq'
    apply (pointsMulEquiv G n X).injective
    apply Subtype.ext
    exact hq'.trans hq.symm

/-- A closed immersion is injective on ALL scheme-test point groups. -/
theorem points_injective (X : Over (NaiveOrthogonal.Base (A := k))) :
    Function.Injective (fun p : X ⟶ object G n => p ≫ inclusion G n) := by
  letI := inclusion_closed G n
  letI : Mono (inclusion G n).left := inferInstance
  letI : Mono (inclusion G n) := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono (inclusion G n)).mp h

/-- The represented kernel is commutative, without a supplied structure. -/
theorem isCommMonObj : IsCommMonObj (object G n) := by
  letI := inclusion_isMonHom G n
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply points_injective G n X
  change (p * q) ≫ inclusion G n = (q * p) ≫ inclusion G n
  rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]

/-- Every test point of the whole kernel has exponent dividing n. -/
theorem points_pow (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object G n) :
    p ^ n = 1 := by
  letI := inclusion_isMonHom G n
  apply points_injective G n X
  change (p ^ n) ≫ inclusion G n = 1 ≫ inclusion G n
  rw [MonObj.pow_comp, MonObj.one_comp]
  exact (existsUnique_lift G n X (p ≫ inclusion G n)).mp ⟨p, rfl,
    fun q h => points_injective G n X h⟩

/-- The entire kernel power morphism is the unit map. -/
theorem whole_power : (𝟙 (object G n)) ^ n = 1 := points_pow G n _ _

end LocalDensityMass.CommutativePowerKernel
