import LocalDensityMass.Foundations.Unipotence.UnitriangularDepthScheme
import LocalDensityMass.Foundations.Unipotence.ClosedSubgroupSolvableSeries

/-! Entire coefficient-depth pullbacks along an arbitrary UT
homomorphism. No monomorphism or image section is required of that homomorphism. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.Unitriangular.Preimage
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance utGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f]
local instance depthGroup (r : ℕ) : GrpObj (Depth.object k n r) := Depth.groupObject k n r
local instance depthClosed (r : ℕ) : IsClosedImmersion (Depth.inclusion k n r).left := Depth.inclusion_closed k n r
local instance depthMono (r : ℕ) : Mono (Depth.inclusion k n r) := Over.mono_of_mono_left _
local instance depthHom (r : ℕ) : IsMonHom (Depth.inclusion k n r) := Depth.inclusion_isMonHom k n r

abbrev object (r : ℕ) := ClosedGroupPreimage.object f (Depth.inclusion k n r)
local instance preimageGroup (r : ℕ) : GrpObj (object f r) :=
  ClosedGroupPreimage.groupObject f (Depth.inclusion k n r)
abbrev inclusion (r : ℕ) : object f r ⟶ G := pullback.fst f (Depth.inclusion k n r)
local instance inclusionHom (r : ℕ) : IsMonHom (inclusion f r) :=
  ClosedGroupPreimage.fst_isMonHom f (Depth.inclusion k n r)
local instance inclusionClosed (r : ℕ) : IsClosedImmersion (inclusion f r).left :=
  ClosedGroupPreimage.fst_closed f (Depth.inclusion k n r)
local instance inclusionMono (r : ℕ) : Mono (inclusion f r) := Over.mono_of_mono_left _

/-- The source-point hom uses the same old UT arrays. -/
def arrays (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ G) →* Unitriangular.Point k n (NaiveOrthogonal.globalRing X) :=
  (Unitriangular.schemePointsMulEquiv k n X).toMonoidHom.comp (GroupSchemeKernel.pointHom f X)

/-- Every pullback point satisfies the entire coefficient equations. -/
theorem inclusion_depth (r : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ object f r) :
    arrays f X (p ≫ inclusion f r) ∈ Unitriangular.depthSubgroup r := by
  change Unitriangular.schemePointsMulEquiv k n X ((p ≫ pullback.fst _ _) ≫ f) ∈ _
  rw [Category.assoc,pullback.condition,← Category.assoc,Depth.inclusion_points]
  exact (Depth.pointsMulEquiv k n r X (p ≫ pullback.snd _ _)).property

/-- A whole regular point satisfying the equations has a whole regular lift. -/
def lift (r : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : arrays f X p ∈ Unitriangular.depthSubgroup r) : X ⟶ object f r :=
  pullback.lift p (Depth.lift k n r (p ≫ f) hp) (Depth.lift_inclusion k n r (p ≫ f) hp).symm

theorem lift_inclusion (r : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : arrays f X p ∈ Unitriangular.depthSubgroup r) : lift f r p hp ≫ inclusion f r = p :=
  pullback.lift_fst _ _ _

/-- Exact all-test range, including the whole nonreduced pullback. -/
theorem inclusion_range (r : ℕ) (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (inclusion f r) X).range =
      (Unitriangular.depthSubgroup r).comap (arrays f X) := by
  apply le_antisymm
  · rintro p ⟨q,rfl⟩
    exact inclusion_depth f r q
  · intro p hp
    exact ⟨lift f r p hp,lift_inclusion f r p hp⟩

/-- The closed inclusion gives uniqueness of the whole lift. -/
theorem lift_unique (r : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : arrays f X p ∈ Unitriangular.depthSubgroup r) (q : X ⟶ object f r)
    (hq : q ≫ inclusion f r = p) : q = lift f r p hp := by
  apply (cancel_mono (inclusion f r)).mp
  rw [hq,lift_inclusion]

/-- The next closed stage is a regular factor, not a pointwise image. -/
def next (r : ℕ) : object f (r+1) ⟶ object f r :=
  lift f r (inclusion f (r+1)) (by
    have h := inclusion_depth f (r+1) (𝟙 (object f (r+1)))
    rw [Category.id_comp] at h
    intro i j hji
    exact h i j (by omega))

theorem next_inclusion (r : ℕ) : next f r ≫ inclusion f r = inclusion f (r+1) := lift_inclusion f r _ _
local instance nextHom (r : ℕ) : IsMonHom (next f r) :=
  GroupSchemeKernel.factor_isMonHom (inclusion f r) (inclusion f (r+1)) (next f r) (next_inclusion f r)
local instance nextClosed (r : ℕ) : IsClosedImmersion (next f r).left := by
  have he : (next f r).left ≫ (inclusion f r).left = (inclusion f (r+1)).left :=
    congrArg (fun q => q.left) (next_inclusion f r)
  haveI : IsClosedImmersion ((next f r).left ≫ (inclusion f r).left) := by rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (next f r).left (inclusion f r).left

/-- All commutators lift whole, even when f has a nontrivial nonreduced kernel. -/
theorem commutator_lifts (r : ℕ) (X : Over (NaiveOrthogonal.Base (A := k))) (x y : X ⟶ object f r) :
    ∃ z : X ⟶ object f (r+1), z ≫ next f r = ⁅x,y⁆ := by
  have hx := inclusion_depth f r x
  have hp : arrays f X (⁅x,y⁆ ≫ inclusion f r) ∈ Unitriangular.depthSubgroup (r+1) := by
    change arrays f X ((GroupSchemeKernel.pointHom (inclusion f r) X) ⁅x,y⁆) ∈ _
    rw [map_commutatorElement,map_commutatorElement]
    exact Unitriangular.shift_commutator _ _ hx
  refine ⟨lift f (r+1) (⁅x,y⁆ ≫ inclusion f r) hp,?_⟩
  apply (cancel_mono (inclusion f r)).mp
  rw [Category.assoc,next_inclusion,lift_inclusion]

/-- Regular universal-product commutator, with no local sections. -/
def commutatorLift (r : ℕ) : object f r ⊗ object f r ⟶ object f (r+1) :=
  Classical.choose (commutator_lifts f r _ (fst _ _) (snd _ _))
theorem commutatorLift_triangle (r : ℕ) :
    commutatorLift f r ≫ next f r = ⁅fst (object f r) (object f r),snd (object f r) (object f r)⁆ :=
  Classical.choose_spec (commutator_lifts f r _ (fst _ _) (snd _ _))

/-- Next-stage ranges are normal on every scheme. -/
theorem next_normal (r : ℕ) (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (next f r) X).range.Normal := by
  apply Subgroup.Normal.of_commutator_le
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  exact commutator_lifts f r X x y

/-- At the finite bound the whole represented morphism is the identity. -/
theorem terminal_identity : inclusion f n ≫ f = 1 := by
  apply (Unitriangular.schemePointsMulEquiv k n (object f n)).injective
  rw [map_one]
  have h := inclusion_depth f n (𝟙 (object f n))
  rw [Category.id_comp,Unitriangular.depthSubgroup_dim] at h
  exact Subgroup.mem_bot.mp h

local instance kernelGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
/-- The terminal whole stage factors into the same kernel of f. -/
def terminalToKernel : object f n ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (inclusion f n) (terminal_identity f)

theorem terminalToKernel_triangle : terminalToKernel f ≫ GroupSchemeKernel.inclusion f = inclusion f n :=
  GroupSchemeKernel.lift_inclusion f _ _
local instance terminalToKernelHom : IsMonHom (terminalToKernel f) := GroupSchemeKernel.lift_isMonHom f _ _
local instance terminalToKernelClosed : IsClosedImmersion (terminalToKernel f).left := GroupSchemeKernel.lift_closed f _ _
local instance terminalToKernelMono : Mono (terminalToKernel f) := Over.mono_of_mono_left _

/-- Terminal series is inherited through a closed group Mono. -/
theorem terminal_series (h : BorelSubgroup.HasSolvableSeries (GroupSchemeKernel.object f)) :
    BorelSubgroup.HasSolvableSeries (object f n) := h.of_mono (terminalToKernel f)

/-- Depth zero is the entire source, with a whole regular inverse lift. -/
def initialLift : G ⟶ object f 0 := lift f 0 (𝟙 G) (by rw [Unitriangular.depthSubgroup_zero]; trivial)
theorem initialLift_triangle : initialLift f ≫ inclusion f 0 = 𝟙 G := lift_inclusion f _ _ _
local instance initialLiftHom : IsMonHom (initialLift f) :=
  GroupSchemeKernel.factor_isMonHom (inclusion f 0) (𝟙 G) (initialLift f) (initialLift_triangle f)
local instance initialLiftMono : Mono (initialLift f) := by
  constructor
  intro Z p q hpq
  have h := congrArg (fun z => z ≫ inclusion f 0) hpq
  simpa only [Category.assoc,initialLift_triangle,Category.comp_id] using h

/-- Finite closed solvable series extends across ANY regular UT
homomorphism with a solvable whole kernel; f need not be Mono or surjective. -/
theorem series (h : BorelSubgroup.HasSolvableSeries (GroupSchemeKernel.object f)) :
    BorelSubgroup.HasSolvableSeries G := by
  have hs : ∀ d r : ℕ, r+d=n → BorelSubgroup.HasSolvableSeries (object f r) := by
    intro d
    induction d with
    | zero =>
      intro r hr
      simp only [Nat.add_zero] at hr
      subst r
      exact terminal_series f h
    | succ d ih =>
      intro r hr
      exact BorelSubgroup.HasSolvableSeries.step (next f r) (next_normal f r)
        (commutator_lifts f r) (ih (r+1) (by omega))
  exact (hs n 0 (by omega)).of_mono (initialLift f)

end LocalDensityMass.Unitriangular.Preimage
