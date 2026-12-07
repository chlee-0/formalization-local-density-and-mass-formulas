import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeProductInclusion
import LocalDensityMass.Foundations.FlagVarieties.Families.IncidenceAction

/-! Finite incidence intersection and its whole universal test property. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.FiniteIncidenceLocus
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {I : Type} [Fintype I]
  (P : Over (NaiveOrthogonal.Base (A := k)))
  (A C : I → Over (NaiveOrthogonal.Base (A := k)))
  (j : ∀ i, C i ⟶ A i) (r : ∀ i, P ⟶ A i)

/-- Pullback of the whole finite product inclusion. -/
abbrev object := pullback (CategoryTheory.Limits.Pi.map j) (CategoryTheory.Limits.Pi.lift r)

def inclusion : object P A C j r ⟶ P := pullback.snd _ _

def piece (i : I) : object P A C j r ⟶ C i := pullback.fst _ _ ≫ CategoryTheory.Limits.Pi.π C i

/-- Exact incidence equation in EACH factor. -/
theorem piece_triangle (i : I) : piece P A C j r i ≫ j i = inclusion P A C j r ≫ r i := by
  have h := congrArg (fun f => pullback.fst (CategoryTheory.Limits.Pi.map j) (CategoryTheory.Limits.Pi.lift r) ≫ f)
    (CategoryTheory.Limits.Pi.map_π j i)
  have hp := congrArg (fun f => f ≫ CategoryTheory.Limits.Pi.π A i) (pullback.condition (f := CategoryTheory.Limits.Pi.map j) (g := CategoryTheory.Limits.Pi.lift r))
  simpa only [piece,inclusion,Category.assoc,CategoryTheory.Limits.Pi.lift_comp_π] using h.symm.trans hp

/-- The whole inclusion is closed, with no nonempty-support premise. -/
theorem inclusion_closed (hc : ∀ i, IsClosedImmersion (j i).left) :
    IsClosedImmersion (inclusion P A C j r).left := by
  have h : IsPullback (pullback.fst (CategoryTheory.Limits.Pi.map j) (CategoryTheory.Limits.Pi.lift r)).left
      (pullback.snd (CategoryTheory.Limits.Pi.map j) (CategoryTheory.Limits.Pi.lift r)).left (CategoryTheory.Limits.Pi.map j).left (CategoryTheory.Limits.Pi.lift r).left :=
    (IsPullback.of_hasPullback (CategoryTheory.Limits.Pi.map j) (CategoryTheory.Limits.Pi.lift r)).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h
    (FiniteSchemeProductInclusion.property (@IsClosedImmersion) j hc)

/-- Whole Mono of the finite closed intersection. -/
theorem inclusion_mono [∀ i, Mono (j i)] : Mono (inclusion P A C j r) := by
  haveI : Mono (CategoryTheory.Limits.Pi.map j) := inferInstance
  dsimp only [inclusion]
  infer_instance

/-- Every Scheme has a UNIQUE whole intersection lift iff EACH whole incidence lifts. -/
theorem lift_iff [∀ i, Mono (j i)]
    (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ P) :
    (∃! z : X ⟶ object P A C j r, z ≫ inclusion P A C j r = x) ↔
      ∀ i, ∃! z : X ⟶ C i, z ≫ j i = x ≫ r i := by
  letI := inclusion_mono P A C j r
  constructor
  · rintro ⟨z,rfl,_⟩ i
    have hz : (z ≫ piece P A C j r i) ≫ j i =
        (z ≫ inclusion P A C j r) ≫ r i := by rw [Category.assoc,piece_triangle,Category.assoc]
    exact ⟨_,hz,fun t ht => (cancel_mono (j i)).mp (ht.trans hz.symm)⟩
  · intro hx
    choose z hz hu using hx
    have he : CategoryTheory.Limits.Pi.lift z ≫ CategoryTheory.Limits.Pi.map j = x ≫ CategoryTheory.Limits.Pi.lift r := by
      apply CategoryTheory.Limits.Pi.hom_ext
      intro i
      simp only [Category.assoc,CategoryTheory.Limits.Pi.map_π,CategoryTheory.Limits.Pi.lift_comp_π]
      rw [← Category.assoc,CategoryTheory.Limits.Pi.lift_comp_π,hz]
    let q := pullback.lift (CategoryTheory.Limits.Pi.lift z) x he
    have hq : q ≫ inclusion P A C j r = x := pullback.lift_snd _ _ _
    exact ⟨q,hq,fun t ht => (cancel_mono (inclusion P A C j r)).mp (ht.trans hq.symm)⟩

end LocalDensityMass.FiniteIncidenceLocus
