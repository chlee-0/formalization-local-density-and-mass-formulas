import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Unique whole-scheme kernel lifts, their group laws and closedness.
No faithful flatness or exactness assertion about another subgroup is needed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupSchemeKernel
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

omit [GrpObj G] [IsMonHom f] in
/-- The unit is closed, so the whole kernel inclusion is a mono. -/
theorem inclusion_mono : Mono (inclusion f) := by
  letI := inclusion_closed f
  exact Over.mono_of_mono_left _

/-- A whole identity equation constructs the unique unit-fibre lift. -/
def lift {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : p ≫ f = 1) : X ⟶ object f :=
  (pointsEquiv f X).symm ⟨p, hp⟩

theorem lift_inclusion {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ G) (hp : p ≫ f = 1) : lift f p hp ≫ inclusion f = p :=
  pullback.lift_fst _ _ _

theorem lift_unique {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ G) (hp : p ≫ f = 1) (q : X ⟶ object f)
    (hq : q ≫ inclusion f = p) : q = lift f p hp := by
  letI := inclusion_mono f
  apply (cancel_mono (inclusion f)).mp
  rw [hq, lift_inclusion]

omit [GrpObj G] [GrpObj H] [IsMonHom f] in
/-- A genuine subgroup mono reflects both whole GROUP diagrams of a factor. -/
theorem factor_isMonHom
    {X Y Z : Over (NaiveOrthogonal.Base (A := k))} [GrpObj X] [GrpObj Y] [GrpObj Z]
    (i : Y ⟶ Z) [Mono i] [IsMonHom i] (p : X ⟶ Z) [IsMonHom p]
    (q : X ⟶ Y) (hq : q ≫ i = p) : IsMonHom q := by
  constructor
  · apply (cancel_mono i).mp
    rw [Category.assoc, hq, IsMonHom.one_hom, IsMonHom.one_hom]
  · apply (cancel_mono i).mp
    calc
      (μ[X] ≫ q) ≫ i = μ[X] ≫ p := by rw [Category.assoc, hq]
      _ = (p ⊗ₘ p) ≫ μ[Z] := IsMonHom.mul_hom p
      _ = ((q ⊗ₘ q) ≫ μ[Y]) ≫ i := by
        rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
          tensorHom_comp_tensorHom, hq]

/-- The true kernel inclusion reflects both whole GROUP diagrams. -/
theorem lift_isMonHom {X : Over (NaiveOrthogonal.Base (A := k))}
    [GrpObj X] (p : X ⟶ G) [IsMonHom p] (hp : p ≫ f = 1) :
    letI := groupObject f
    IsMonHom (lift f p hp) := by
  letI := groupObject f
  letI := inclusion_isMonHom f
  letI := inclusion_mono f
  exact factor_isMonHom (inclusion f) p (lift f p hp) (lift_inclusion f p hp)

/-- Closedness of the whole map implies closedness of its true lift. -/
theorem lift_closed {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ G) [IsClosedImmersion p.left] (hp : p ≫ f = 1) :
    IsClosedImmersion (lift f p hp).left := by
  letI := inclusion_closed f
  have he : (lift f p hp).left ≫ (inclusion f).left = p.left :=
    congrArg (fun q => q.left) (lift_inclusion f p hp)
  haveI : IsClosedImmersion ((lift f p hp).left ≫ (inclusion f).left) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (lift f p hp).left (inclusion f).left

end LocalDensityMass.GroupSchemeKernel
