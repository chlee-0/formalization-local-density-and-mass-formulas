import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagGroup
import LocalDensityMass.Lattice.CompleteFlagBasis
import LocalDensityMass.Foundations.Representations.ProjectiveRegularScalarAction
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Regular diagonal characters of a triangular representation, and
their entire unit fibres. Characters retain both arrays after
change of basis. No faithfulness or reducedness is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct commutatorElement
universe u
namespace LocalDensityMass.TriangularCharacters
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  {n N : ℕ} (b : Basis (Fin n) k V) (c : Basis (Fin N) k V)
  (r : SchemeLinear.Representation H b)

local instance originalGLGroup : GrpObj (Unitriangular.glObject k n) :=
  NaiveOrthogonal.groupObject 0

/-- The same representation in a second basis, on every scheme. -/
def arrays (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ H) →* NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) k)
      (NaiveOrthogonal.globalRing X) :=
  (LoweringBasis.pointConjugateMulEquiv b c (NaiveOrthogonal.globalRing X)).toMonoidHom.comp
    ((NaiveOrthogonal.schemePointsMulEquiv 0 X).toMonoidHom.comp
      (SchemeLinear.testPoints H b r X))

/-- Pullback retains both conjugated arrays over the whole Gamma. -/
theorem arrays_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ H) :
    arrays H b c r X (f ≫ p) =
      (arrays H b c r Y p).map 0 (NaiveOrthogonal.globalPullback f) := by
  have he := RepresentationOrbit.arrays_precompose H b r f p
  apply NaiveOrthogonal.Point.ext
  · change LoweringBasis.conjugate b c _ (RepresentationOrbit.arrays H b r X (f ≫ p)).matrix = _
    rw [he]
    exact (LoweringBasis.conjugate_map b c (NaiveOrthogonal.globalPullback f) _).symm
  · change LoweringBasis.conjugate b c _ (RepresentationOrbit.arrays H b r X (f ≫ p)).inverse = _
    rw [he]
    exact (LoweringBasis.conjugate_map b c (NaiveOrthogonal.globalPullback f) _).symm

variable (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H),
  TriangularPoints.upper (arrays H b c r X p).matrix ∧
  TriangularPoints.upper (arrays H b c r X p).inverse)

/-- Diagonal units use the inverse diagonal coefficients. -/
def diagonal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ H) →* (Fin N → (NaiveOrthogonal.globalRing X)ˣ) :=
  TriangularPoints.diagonal.comp {
    toFun p := ⟨arrays H b c r X p,ht X p⟩
    map_one' := Subtype.ext (map_one (arrays H b c r X))
    map_mul' p q := Subtype.ext (map_mul (arrays H b c r X) p q) }

theorem diagonal_val (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ H) (i : Fin N) :
    (diagonal H b c r ht X p i).val = (arrays H b c r X p).matrix i i := rfl

theorem diagonal_inverse (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ H) (i : Fin N) :
    ((diagonal H b c r ht X p i)⁻¹).val = (arrays H b c r X p).inverse i i := rfl

theorem diagonal_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ H) (i : Fin N) :
    diagonal H b c r ht X (f ≫ p) i =
      Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom
        (diagonal H b c r ht Y p i) := by
  apply Units.ext
  rw [diagonal_val,Units.coe_map,diagonal_val,arrays_precompose]
  rfl

local instance diagonalGLGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

/-- A regular map to EXISTING GL1 from its universal diagonal unit. -/
def character (i : Fin N) : H ⟶ Unitriangular.glObject k 1 :=
  (RepresentationProjectiveCharts.scalarUnitEquiv H).symm
    (diagonal H b c r ht H (𝟙 H) i)

theorem character_on_tests (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    RepresentationProjectiveCharts.scalarUnitEquiv X (p ≫ character H b c r ht i) =
      diagonal H b c r ht X p i := by
  rw [RepresentationProjectiveCharts.scalarUnitEquiv_precompose,character,
    MulEquiv.apply_symm_apply,← diagonal_precompose,Category.comp_id]

/-- Both group diagrams follow from diagonal multiplicativity. -/
theorem character_isMonHom (i : Fin N) : IsMonHom (character H b c r ht i) := by
  constructor
  · apply (RepresentationProjectiveCharts.scalarUnitEquiv _).injective
    have he := character_on_tests H b c r ht i (𝟙_ _) (1 : (𝟙_ _) ⟶ H)
    rw [map_one] at he
    have hu : toUnit (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) = 𝟙 _ :=
      toUnit_unique _ _
    simpa only [Hom.one_def,hu,Category.id_comp,Pi.one_apply] using
      he.trans (map_one (RepresentationProjectiveCharts.scalarUnitEquiv _)).symm
  · apply (RepresentationProjectiveCharts.scalarUnitEquiv _).injective
    have he := character_on_tests H b c r ht i (H ⊗ H) ((fst H H)*(snd H H))
    rw [map_mul] at he
    change _ = diagonal H b c r ht _ (fst H H) i * diagonal H b c r ht _ (snd H H) i at he
    rw [← character_on_tests H b c r ht i,← character_on_tests H b c r ht i,← map_mul] at he
    have heq : (character H b c r ht i ⊗ₘ character H b c r ht i) =
        lift (fst H H ≫ character H b c r ht i) (snd H H ≫ character H b c r ht i) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [tensorHom_fst,tensorHom_snd,lift_fst,lift_snd]
    simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp,heq] using he

/-- Exact whole identity criterion on every scheme, including empty tests. -/
theorem character_identity_iff (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    p ≫ character H b c r ht i = 1 ↔ (arrays H b c r X p).matrix i i = 1 := by
  rw [← (RepresentationProjectiveCharts.scalarUnitEquiv X).injective.eq_iff,
    character_on_tests,map_one]
  exact ⟨fun he => congrArg Units.val he,fun he => Units.ext he⟩

local instance diagonalCharacterGroup (i : Fin N) : IsMonHom (character H b c r ht i) :=
  character_isMonHom H b c r ht i

/-- Entire character kernel. No radical or reduced replacement. -/
abbrev kernel (i : Fin N) := GroupSchemeKernel.object (character H b c r ht i)

/-- Its universal point forces the diagonal coefficient to one. -/
theorem kernel_diagonal (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ kernel H b c r ht i) :
    (arrays H b c r X (p ≫ GroupSchemeKernel.inclusion (character H b c r ht i))).matrix i i = 1 := by
  apply (character_identity_iff H b c r ht i X _).mp
  rw [Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]

/-- Every identity-valued diagonal has a UNIQUE regular whole-kernel lift. -/
theorem kernel_lift_iff (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    (∃! q : X ⟶ kernel H b c r ht i,
      q ≫ GroupSchemeKernel.inclusion (character H b c r ht i) = p) ↔
      (arrays H b c r X p).matrix i i = 1 := by
  constructor
  · rintro ⟨q,hq,_⟩
    rw [← hq]
    exact kernel_diagonal H b c r ht i X q
  · intro hp
    have he := (character_identity_iff H b c r ht i X p).mpr hp
    exact ⟨GroupSchemeKernel.lift _ p he,GroupSchemeKernel.lift_inclusion _ p he,
      fun q hq => GroupSchemeKernel.lift_unique _ p he q hq⟩

/-- Group of the entire character unit fibre. -/
def kernelGroup (i : Fin N) : GrpObj (kernel H b c r ht i) :=
  GroupSchemeKernel.groupObject (character H b c r ht i)

/-- Character kernels are closed, without smoothness or reducedness. -/
theorem kernel_closed (i : Fin N) :
    IsClosedImmersion (GroupSchemeKernel.inclusion (character H b c r ht i)).left :=
  GroupSchemeKernel.inclusion_closed _

/-- The kernel inclusion has normal range on every scheme. -/
theorem kernel_normal (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := GroupSchemeKernel.groupObject (character H b c r ht i)
    letI := GroupSchemeKernel.inclusion_isMonHom (character H b c r ht i)
    (GroupSchemeKernel.pointHom (GroupSchemeKernel.inclusion (character H b c r ht i)) X).range.Normal := by
  letI := GroupSchemeKernel.groupObject (character H b c r ht i)
  letI := GroupSchemeKernel.inclusion_isMonHom (character H b c r ht i)
  have he : (GroupSchemeKernel.pointHom (GroupSchemeKernel.inclusion (character H b c r ht i)) X).range =
      (GroupSchemeKernel.pointHom (character H b c r ht i) X).ker := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact (GroupSchemeKernel.pointsEquiv (character H b c r ht i) X q).property
    · intro hp
      exact ⟨GroupSchemeKernel.lift _ p hp,GroupSchemeKernel.lift_inclusion _ p hp⟩
  rw [he]
  infer_instance

/-- Every commutator kills the regular diagonal character. -/
theorem commutator_identity (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H) :
    ⁅p,q⁆ ≫ character H b c r ht i = 1 := by
  apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
  change RepresentationProjectiveCharts.scalarUnitEquiv X
    (GroupSchemeKernel.pointHom (character H b c r ht i) X ⁅p,q⁆) = _
  rw [map_commutatorElement,map_commutatorElement,map_one,
    commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

/-- Whole regular lift on the universal product, not just a point equation. -/
def commutatorLift (i : Fin N) : H ⊗ H ⟶ kernel H b c r ht i :=
  GroupSchemeKernel.lift _ ⁅fst H H,snd H H⁆
    (commutator_identity H b c r ht i _ _ _)

theorem commutatorLift_inclusion (i : Fin N) :
    commutatorLift H b c r ht i ≫ GroupSchemeKernel.inclusion (character H b c r ht i) =
      ⁅fst H H,snd H H⁆ := GroupSchemeKernel.lift_inclusion _ _ _

/-- Every scheme receives a unique entire commutator lift. -/
theorem commutator_lift (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H) :
    ∃! z : X ⟶ kernel H b c r ht i,
      z ≫ GroupSchemeKernel.inclusion (character H b c r ht i) = ⁅p,q⁆ :=
  (kernel_lift_iff H b c r ht i X ⁅p,q⁆).mpr
    ((character_identity_iff H b c r ht i X _).mp
      (commutator_identity H b c r ht i X p q))

include ht in
/-- Both whole commutator arrays are unitriangular, in the same basis. -/
theorem commutator_unitriangular
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H) :
    Unitriangular.entries (arrays H b c r X ⁅p,q⁆).matrix ∧
      Unitriangular.entries (arrays H b c r X ⁅p,q⁆).inverse := by
  have hd : diagonal H b c r ht X ⁅p,q⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact ⟨TriangularPoints.unitriangular_entries (ht X ⁅p,q⁆).1
    (fun i => congrArg (fun d : Fin N → (NaiveOrthogonal.globalRing X)ˣ => (d i).val) hd),
    TriangularPoints.unitriangular_entries (ht X ⁅p,q⁆).2
    (fun i => congrArg (fun d : Fin N → (NaiveOrthogonal.globalRing X)ˣ => ((d i)⁻¹).val) hd)⟩

end LocalDensityMass.TriangularCharacters

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n N : ℕ} (b : Basis (Fin n) k V) (c : Basis (Fin N) k V)
  (r : Representation G b) (s : List (Submodule k V))

local instance diagonalFlagGroup : GrpObj (flagClosedObject G b r s) := flagGroupObject G b r s
local instance diagonalFlagInclusionGroup : IsMonHom (flagClosedInclusion G b r s) :=
  flagClosedInclusion_isMonHom G b r s
local instance diagonalOldGLGroup : GrpObj (Unitriangular.glObject k n) :=
  NaiveOrthogonal.groupObject 0

/-- Restriction retains the same representation and both exact basis arrays. -/
theorem flag_arrays_restrict (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ flagClosedObject G b r s) :
    TriangularCharacters.arrays _ b c (restrictRepresentation b r (flagClosedInclusion G b r s)) X p =
      LoweringBasis.pointConjugate b c (NaiveOrthogonal.globalRing X)
        (RepresentationOrbit.arrays G b r X (p ≫ flagClosedInclusion G b r s)) := by
  change LoweringBasis.pointConjugate b c _ (NaiveOrthogonal.schemePointsMulEquiv 0 X
      (p ≫ (flagClosedInclusion G b r s ≫ r.morphism))) = _
  exact congrArg (fun t : X ⟶ Unitriangular.glObject k n =>
    LoweringBasis.pointConjugate b c _ (NaiveOrthogonal.schemePointsMulEquiv 0 X t))
      (Category.assoc p (flagClosedInclusion G b r s) r.morphism).symm

/-- Entire flag points are triangular in ANY prefix-adapted basis. -/
theorem flag_arrays_upper
    (hc : ∀ j : Fin N, Submodule.span k {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ flagClosedObject G b r s) :
    TriangularPoints.upper (TriangularCharacters.arrays _ b c
      (restrictRepresentation b r (flagClosedInclusion G b r s)) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays _ b c
      (restrictRepresentation b r (flagClosedInclusion G b r s)) X p).inverse := by
  rw [flag_arrays_restrict]
  constructor
  · exact CompleteFlagBasis.preserves_conjugate_upper c _ b s hc _
      (fun W hW z hz => flagClosed_point_preserves b G r s X p W hW false z hz)
  · exact CompleteFlagBasis.preserves_conjugate_upper c _ b s hc _
      (fun W hW z hz => flagClosed_point_preserves b G r s X p W hW true z hz)

end LocalDensityMass.SchemeLinear
