import LocalDensityMass.Foundations.FlagVarieties.AffineBorelExistence

/-! Pull back closed normal-series stages along a group monomorphism.
The entire pullback is used, with whole commutator lifts on every scheme. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.ClosedGroupPreimage
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {S H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj S] [GrpObj H] [GrpObj N]
  (f : S ⟶ H) [IsMonHom f] (j : N ⟶ H) [IsMonHom j] [Mono j]

abbrev object : Over (NaiveOrthogonal.Base (A := k)) := pullback f j

def pointSubgroup (X : Over (NaiveOrthogonal.Base (A := k))) : Subgroup (X ⟶ S) :=
  (GroupSchemeKernel.pointHom j X).range.comap (GroupSchemeKernel.pointHom f X)

/-- The pullback represents the subgroup preimage on every test. -/
def pointsEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object f j) ≃ pointSubgroup f j X where
  toFun p := ⟨p ≫ pullback.fst f j, ⟨p ≫ pullback.snd f j, by
    change (p ≫ pullback.snd f j) ≫ j = (p ≫ pullback.fst f j) ≫ f
    rw [Category.assoc, Category.assoc, pullback.condition]⟩⟩
  invFun p := pullback.lift p.val
    (Classical.choose (show ∃ z : X ⟶ N, z ≫ j = p.val ≫ f from p.property))
    (Classical.choose_spec (show ∃ z : X ⟶ N, z ≫ j = p.val ≫ f from p.property)).symm
  left_inv p := by
    apply (cancel_mono (pullback.fst f j)).mp
    change pullback.lift _ _ _ ≫ pullback.fst f j = p ≫ pullback.fst f j
    exact pullback.lift_fst _ _ _
  right_inv p := Subtype.ext (pullback.lift_fst _ _ _)

def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (pointSubgroup f j X.unop)
  map h := GrpCat.ofHom {
    toFun p := ⟨h.unop ≫ p.val, by
      obtain ⟨z,hz⟩ := p.property
      exact ⟨h.unop ≫ z, by
        change (h.unop ≫ z) ≫ j = (h.unop ≫ p.val) ≫ f
        rw [Category.assoc, Category.assoc, show z ≫ j = p.val ≫ f from hz]⟩⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' p q := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.id_comp _)
  map_comp h l := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.assoc _ _ _)

def represented : (pointPresheaf f j ⋙ forget GrpCat).RepresentableBy (object f j) where
  homEquiv {X} := pointsEquiv f j X
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Group structure of the entire subgroup pullback. -/
def groupObject : GrpObj (object f j) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf f j) (represented f j)

def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject f j
    (X ⟶ object f j) ≃* pointSubgroup f j X := by
  letI := groupObject f j
  exact { toEquiv := pointsEquiv f j X
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf f j)
            (represented f j)).hom.app (op X)).hom.map_mul }

def firstPointHom (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject f j
    (X ⟶ object f j) →* (X ⟶ S) := by
  letI := groupObject f j
  exact (pointSubgroup f j X).subtype.comp (pointsMulEquiv f j X).toMonoidHom

/-- The first projection respects both group diagrams. -/
theorem fst_isMonHom : letI := groupObject f j; IsMonHom (pullback.fst f j) := by
  letI := groupObject f j
  constructor
  · rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact (firstPointHom f j (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (firstPointHom f j (object f j ⊗ object f j)).map_mul (fst _ _) (snd _ _)
    change (fst (object f j) (object f j) * snd (object f j) (object f j)) ≫
      pullback.fst f j = _ at h
    change (fst (object f j) (object f j) * snd (object f j) (object f j)) ≫
      pullback.fst f j = (pullback.fst f j ⊗ₘ pullback.fst f j) ≫ μ
    rw [h]
    change (fst (object f j) (object f j) ≫ pullback.fst f j) *
      (snd (object f j) (object f j) ≫ pullback.fst f j) = _
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

/-- Cancellation in the OLD subgroup proves both second-projection group laws. -/
theorem snd_isMonHom : letI := groupObject f j; IsMonHom (pullback.snd f j) := by
  letI := groupObject f j
  letI := fst_isMonHom f j
  exact GroupSchemeKernel.factor_isMonHom j (pullback.fst f j ≫ f)
    (pullback.snd f j) pullback.condition.symm

/-- The literal first-projection range is EXACTLY the whole subgroup preimage. -/
theorem fst_range (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject f j
    letI := fst_isMonHom f j
    (GroupSchemeKernel.pointHom (pullback.fst f j) X).range = pointSubgroup f j X := by
  letI := groupObject f j
  letI := fst_isMonHom f j
  apply le_antisymm
  · rintro p ⟨q,rfl⟩
    exact (pointsEquiv f j X q).property
  · intro p hp
    exact ⟨(pointsEquiv f j X).symm ⟨p,hp⟩,
      congrArg Subtype.val ((pointsEquiv f j X).apply_symm_apply ⟨p,hp⟩)⟩

/-- The OLD closed subgroup pulls back as a closed immersion. -/
theorem fst_closed [IsClosedImmersion j.left] : IsClosedImmersion (pullback.fst f j).left := by
  have h : IsPullback (pullback.fst f j).left (pullback.snd f j).left f.left j.left :=
    (IsPullback.of_hasPullback f j).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip
    (inferInstance : IsClosedImmersion j.left)

end LocalDensityMass.ClosedGroupPreimage

namespace LocalDensityMass.BorelSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Finite solvable series restrict along ANY group Mono.
Every normal stage is an entire closed pullback, including nonreduced stages. -/
theorem HasSolvableSeries.of_mono {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
    (h : HasSolvableSeries H) :
    ∀ {S : Over (NaiveOrthogonal.Base (A := k))} [GrpObj S]
      (f : S ⟶ H) [IsMonHom f] [Mono f], HasSolvableSeries S := by
  induction h with
  | trivial ht =>
    intro S _ f _ _
    apply HasSolvableSeries.trivial
    intro X p
    apply (cancel_mono f).mp
    rw [ht X (p ≫ f), MonObj.one_comp]
  | @step H N _ _ j _ _ hn hc hs ih =>
    intro S _ f _ _
    letI : Mono j := Over.mono_of_mono_left _
    letI := ClosedGroupPreimage.groupObject f j
    letI := ClosedGroupPreimage.fst_isMonHom f j
    letI := ClosedGroupPreimage.snd_isMonHom f j
    letI := ClosedGroupPreimage.fst_closed f j
    apply HasSolvableSeries.step (pullback.fst f j)
    · intro X
      rw [ClosedGroupPreimage.fst_range f j X]
      letI := hn X
      exact Subgroup.Normal.comap (hn X) (GroupSchemeKernel.pointHom f X)
    · intro X x y
      obtain ⟨z,hz⟩ := hc X (x ≫ f) (y ≫ f)
      refine ⟨pullback.lift ⁅x,y⁆ z ?_, pullback.lift_fst _ _ _⟩
      rw [hz]
      exact map_commutatorElement (GroupSchemeKernel.pointHom f X) x y
    · exact ih (pullback.snd f j)

end LocalDensityMass.BorelSubgroup
