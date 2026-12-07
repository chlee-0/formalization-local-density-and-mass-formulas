import LocalDensityMass.Foundations.Unipotence.UnitriangularLeadingCoordinate
import LocalDensityMass.Foundations.Representations.WholeCharacterIntersection

/-! Finite whole leading-coordinate intersections in the same depth pullbacks.
The complete intersection is group-isomorphic to the OLD next height stage. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.Unitriangular
variable {T : Type u} [CommRing T] {n d : ℕ}

/-- The next whole depth is precisely the vanishing of every leading entry. -/
theorem shift_succ_iff_leading (M : Matrix (Fin n) (Fin n) T)
    (hM : Shift (d+1) (M-1)) :
    Shift ((d+1)+1) (M-1) ↔ ∀ (i j : Fin n), j.val=i.val+(d+1) → M i j=0 := by
  constructor
  · intro h i j hij
    have hne : i≠j := by intro h; subst j; omega
    simpa only [Matrix.sub_apply,Matrix.one_apply,ite_eq_right hne,sub_zero] using h i j (by omega)
  · intro h i j hij
    by_cases hlt : j.val < i.val+(d+1)
    · exact hM i j hlt
    · have he : j.val=i.val+(d+1) := by omega
      have hne : i≠j := by intro h; subst j; omega
      simp only [Matrix.sub_apply,h i j he,Matrix.one_apply,ite_eq_right hne,sub_zero]

end LocalDensityMass.Unitriangular
namespace LocalDensityMass.Unitriangular.Preimage.LeadingIntersection
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance intersectionUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f] (d : ℕ)
local instance intersectionDepthGroup (r : ℕ) : GrpObj (Depth.object k n r) := Depth.groupObject k n r
local instance intersectionDepthHom (r : ℕ) : IsMonHom (Depth.inclusion k n r) := Depth.inclusion_isMonHom k n r
local instance intersectionDepthClosed (r : ℕ) : IsClosedImmersion (Depth.inclusion k n r).left := Depth.inclusion_closed k n r
local instance intersectionDepthMono (r : ℕ) : Mono (Depth.inclusion k n r) := Over.mono_of_mono_left _
local instance intersectionPreimageGroup (r : ℕ) : GrpObj (Preimage.object (k := k) f r) := ClosedGroupPreimage.groupObject f (Depth.inclusion k n r)
local instance intersectionPreimageHom (r : ℕ) : IsMonHom (Preimage.inclusion (k := k) f r) := ClosedGroupPreimage.fst_isMonHom f (Depth.inclusion k n r)
local instance intersectionPreimageClosed (r : ℕ) : IsClosedImmersion (Preimage.inclusion (k := k) f r).left := ClosedGroupPreimage.fst_closed f (Depth.inclusion k n r)
local instance intersectionPreimageMono (r : ℕ) : Mono (Preimage.inclusion (k := k) f r) := Over.mono_of_mono_left _
local instance intersectionGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

def indices (n d : ℕ) : List ({ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) := by classical exact Finset.univ.toList

theorem mem_indices (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) : a ∈ indices n d := by classical simp [indices]

theorem indices_nodup : (indices n d).Nodup := by classical exact Finset.nodup_toList _

/-- Includes N=0 and N=1 without a positive-rank assumption. -/
theorem indices_empty (h : n ≤ d+1) : indices n d=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have hj := a.val.2.isLt
  have he := a.property
  omega

def character (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) : WholeCharacterIntersection.Character (Preimage.object (k := k) f d) :=
  ⟨Leading.map f d a.val.1 a.val.2,Leading.isMonHom f d a.val.1 a.val.2 a.property⟩

/-- Reuse the EXISTING whole additive-character intersection, including no cuts. -/
def stage (cs : List ({ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})) : WholeCharacterIntersection.Stage (Preimage.object (k := k) f d) :=
  WholeCharacterIntersection.stage (cs.map (character f d))

/-- All tests retain exactly the selected leading-coordinate equations. -/
theorem unique_lift (cs : List ({ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})) (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Preimage.object (k := k) f d) :
    (∃! y : X ⟶ (stage f d cs).object, y ≫ (stage f d cs).inclusion=x) ↔
      ∀ a ∈ cs, x ≫ Leading.map f d a.val.1 a.val.2=1 := by
  dsimp only [stage]
  rw [WholeCharacterIntersection.unique_lift]
  constructor
  · intro h a ha
    exact h (character f d a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h χ hχ
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hχ
    exact h a ha

/-- All leading coordinates vanish exactly when the OLD next stage receives a unique lift. -/
theorem next_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Preimage.object (k := k) f d) :
    (∃! y : X ⟶ Preimage.object (k := k) f (d+1), y ≫ Preimage.next f d=x) ↔
      ∀ (i j : Fin n), j.val=i.val+(d+1) → x ≫ Leading.map f d i j=1 := by
  constructor
  · rintro ⟨y,hy,_⟩ i j hij
    apply (Leading.zero_iff f d i j X x).mpr
    have he : x ≫ Preimage.inclusion (k := k) f d = y ≫ Preimage.inclusion (k := k) f (d+1) := by
      rw [← hy,Category.assoc,Preimage.next_inclusion]
    rw [he]
    have hne : i≠j := by intro h; subst j; omega
    simpa only [Matrix.sub_apply,Matrix.one_apply,ite_eq_right hne,sub_zero] using
      (Preimage.inclusion_depth f (d+1) y i j (by omega))
  · intro h
    have hx : Preimage.arrays f X (x≫Preimage.inclusion (k := k) f d) ∈ depthSubgroup (d+1) := by
      apply (shift_succ_iff_leading _ (Preimage.inclusion_depth f d x)).mpr
      intro i j hij
      exact (Leading.zero_iff f d i j X x).mp (h i j hij)
    let y := Preimage.lift f (d+1) (x≫Preimage.inclusion (k := k) f d) hx
    have hy : y ≫ Preimage.next f d=x := by
      apply (cancel_mono (Preimage.inclusion (k := k) f d)).mp
      rw [Category.assoc,Preimage.next_inclusion,Preimage.lift_inclusion]
    refine ⟨y,hy,?_⟩
    intro z hz
    apply (cancel_mono (Preimage.inclusion (k := k) f (d+1))).mp
    have hz' := congrArg (fun a => a ≫ Preimage.inclusion (k := k) f d) (hz.trans hy.symm)
    simpa only [Category.assoc,Preimage.next_inclusion] using hz'

/-- Complete finite intersection and next whole height have identical unique lift criteria. -/
theorem complete_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Preimage.object (k := k) f d) :
    (∃! y : X ⟶ (stage f d (indices n d)).object,
      y ≫ (stage f d (indices n d)).inclusion=x) ↔
    (∃! y : X ⟶ Preimage.object (k := k) f (d+1), y ≫ Preimage.next f d=x) := by
  rw [unique_lift,next_lifts]
  constructor
  · intro h i j hij
    exact h ⟨(i,j),hij⟩ (mem_indices d _)
  · intro h a _
    exact h a.val.1 a.val.2 a.property

local instance intersectionNextHom : IsMonHom (Preimage.next f d) := Preimage.nextHom f d
local instance intersectionNextClosed : IsClosedImmersion (Preimage.next f d).left := Preimage.nextClosed f d
local instance intersectionNextMono : Mono (Preimage.next f d) := Over.mono_of_mono_left _
local instance intersectionCompleteGroup : GrpObj (stage f d (indices n d)).object := (stage f d (indices n d)).group
local instance intersectionCompleteHom : IsMonHom (stage f d (indices n d)).inclusion := (stage f d (indices n d)).isMonHom
local instance intersectionCompleteClosed : IsClosedImmersion (stage f d (indices n d)).inclusion.left := (stage f d (indices n d)).closed
local instance intersectionCompleteMono : Mono (stage f d (indices n d)).inclusion := Over.mono_of_mono_left _

def toComplete : Preimage.object (k := k) f (d+1) ⟶ (stage f d (indices n d)).object :=
  Classical.choose ((complete_lifts f d _ (Preimage.next f d)).mpr
    ⟨𝟙 _,Category.id_comp _,fun y hy => (cancel_mono (Preimage.next f d)).mp (by simpa using hy)⟩)

theorem toComplete_triangle : toComplete f d ≫ (stage f d (indices n d)).inclusion=Preimage.next f d :=
  (Classical.choose_spec ((complete_lifts f d _ (Preimage.next f d)).mpr
    ⟨𝟙 _,Category.id_comp _,fun y hy => (cancel_mono (Preimage.next f d)).mp (by simpa using hy)⟩)).1

def fromComplete : (stage f d (indices n d)).object ⟶ Preimage.object (k := k) f (d+1) :=
  Classical.choose ((complete_lifts f d _ (stage f d (indices n d)).inclusion).mp
    ⟨𝟙 _,Category.id_comp _,fun y hy => (cancel_mono (stage f d (indices n d)).inclusion).mp (by simpa using hy)⟩)

theorem fromComplete_triangle : fromComplete f d ≫ Preimage.next f d=(stage f d (indices n d)).inclusion :=
  (Classical.choose_spec ((complete_lifts f d _ (stage f d (indices n d)).inclusion).mp
    ⟨𝟙 _,Category.id_comp _,fun y hy => (cancel_mono (stage f d (indices n d)).inclusion).mp (by simpa using hy)⟩)).1

/-- Next depth and complete finite intersection, with both whole inverse laws. -/
def completeIso : Preimage.object (k := k) f (d+1) ≅ (stage f d (indices n d)).object where
  hom := toComplete f d
  inv := fromComplete f d
  hom_inv_id := by
    apply (cancel_mono (Preimage.next f d)).mp
    rw [Category.assoc,fromComplete_triangle,toComplete_triangle,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (stage f d (indices n d)).inclusion).mp
    rw [Category.assoc,toComplete_triangle,fromComplete_triangle,Category.id_comp]

theorem completeIso_group : IsMonHom (completeIso f d).hom ∧ IsMonHom (completeIso f d).inv :=
  ⟨GroupSchemeKernel.factor_isMonHom (stage f d (indices n d)).inclusion
      (Preimage.next f d) (toComplete f d) (toComplete_triangle f d),
    GroupSchemeKernel.factor_isMonHom (Preimage.next f d)
      (stage f d (indices n d)).inclusion (fromComplete f d) (fromComplete_triangle f d)⟩

/-- The comparison retains both inclusion triangles in the source. -/
theorem completeIso_triangles :
    (completeIso f d).hom ≫ ((stage f d (indices n d)).inclusion ≫ Preimage.inclusion (k := k) f d)=
      Preimage.inclusion (k := k) f (d+1) ∧
    (completeIso f d).inv ≫ Preimage.inclusion (k := k) f (d+1)=
      (stage f d (indices n d)).inclusion ≫ Preimage.inclusion (k := k) f d := by
  change toComplete f d ≫ ((stage f d (indices n d)).inclusion ≫ Preimage.inclusion (k := k) f d)=_ ∧
    fromComplete f d ≫ Preimage.inclusion (k := k) f (d+1)=_
  constructor
  · rw [← Category.assoc,toComplete_triangle,Preimage.next_inclusion]
  · rw [← Preimage.next_inclusion f d,← Category.assoc,fromComplete_triangle]

/-- Every finite head step is the EXISTING regular Ga-kernel pullback. -/
theorem step_geometry (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) :
    letI := (stage f d cs).group
    letI := (WholeCharacterIntersection.cut (stage f d cs) (character f d a)).group
    IsMonHom (WholeCharacterIntersection.projection (stage f d cs) (character f d a)) ∧
      IsClosedImmersion (WholeCharacterIntersection.projection (stage f d cs) (character f d a)).left ∧
      IsPullback (WholeCharacterIntersection.projection (stage f d cs) (character f d a)) (toUnit _)
        ((stage f d cs).inclusion ≫ Leading.map f d a.val.1 a.val.2) η[AdditiveGroupScheme.object k] :=
  WholeCharacterIntersection.step_geometry (stage f d cs) (character f d a)

theorem step_triangle (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}) :
    WholeCharacterIntersection.projection (stage f d cs) (character f d a) ≫ (stage f d cs).inclusion =
      (stage f d (a::cs)).inclusion := rfl

end LocalDensityMass.Unitriangular.Preimage.LeadingIntersection

namespace LocalDensityMass.TriangularLeadingIntersection
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance leadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance leadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance leadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance leadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance leadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance leadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance leadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance leadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance leadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance leadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance intersectionStageGroup : GrpObj (J).object := (J).group
local instance intersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance intersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance intersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _

/-- Every selected coefficient remains zero under the whole conjugation. -/
theorem conjugate_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) (z : X ⟶ (J).object) :
    ∃! w : X ⟶ (J).object, w ≫ (J).inclusion =
      lift g (z ≫ (J).inclusion) ≫ TriangularKernelDepth.conjugation q b c ρ ht f hf d := by
  let p := z ≫ (J).inclusion
  have hz := (Unitriangular.Preimage.LeadingIntersection.unique_lift f d cs X p).mp
    ⟨z,rfl,fun y hy => (cancel_mono (J).inclusion).mp hy⟩
  apply (Unitriangular.Preimage.LeadingIntersection.unique_lift f d cs X _).mpr
  intro a ha
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k X
    ((lift g p ≫ TriangularKernelDepth.conjugation q b c ρ ht f hf d) ≫
      Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2)).toAdd =
        (AdditiveGroupScheme.schemePointsMulEquiv k X 1).toAdd
  have hv := congrArg (fun h => (AdditiveGroupScheme.schemePointsMulEquiv k X h).toAdd) (hz a ha)
  rw [AdditiveGroupScheme.schemePoints_one] at hv
  rw [TriangularKernelDepth.leading_conjugation q b c ρ ht f hf d a.val.1 a.val.2 a.property X g p,
    hv,mul_zero,zero_mul,AdditiveGroupScheme.schemePoints_one]

/-- Regular conjugation on any finite whole leading-coordinate intersection. -/
def conjugation : G ⊗ (J).object ⟶ (J).object :=
  Classical.choose (conjugate_lifts q b c ρ ht f hf d cs _ (fst _ _) (snd _ _))

theorem conjugation_triangle : conjugation q b c ρ ht f hf d cs ≫ (J).inclusion =
    lift (fst _ _) (snd _ _ ≫ (J).inclusion) ≫ TriangularKernelDepth.conjugation q b c ρ ht f hf d :=
  (Classical.choose_spec (conjugate_lifts q b c ρ ht f hf d cs _ (fst _ _) (snd _ _))).1

include ht hf in
/-- Every finite partial intersection is normal in the entire ambient group. -/
theorem ambient_normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom ((J).inclusion ≫
      (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)) X).range.Normal := by
  constructor
  intro x hx g
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,hw,_⟩ := conjugate_lifts q b c ρ ht f hf d cs X g z
  refine ⟨w,?_⟩
  change w ≫ ((J).inclusion ≫
    (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)) = _
  rw [← Category.assoc,hw,TriangularKernelDepth.conjugation_tests,
    TriangularKernelDepth.conjugateLift_triangle,Category.assoc]
  rfl

end LocalDensityMass.TriangularLeadingIntersection
