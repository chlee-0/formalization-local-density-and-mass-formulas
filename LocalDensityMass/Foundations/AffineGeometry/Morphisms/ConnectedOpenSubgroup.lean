import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! A connected group maps into every clopen subgroup. The whole
scheme factor and its group laws follow from topology and the open immersion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ConnectedOpenSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {X H G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj X] [GrpObj H] [GrpObj G]
  [ConnectedSpace X.left] (j : H ⟶ G) [IsMonHom j]
  [IsOpenImmersion j.left] [IsClosedImmersion j.left] (f : X ⟶ G) [IsMonHom f]

local instance subgroupMono : Mono j := Over.mono_of_mono_left j

/-- Clopen preimage is nonempty at the source unit, hence
contains the whole connected source. No image-containment certificate. -/
theorem range_subset : Set.range f.left ⊆ Set.range j.left := by
  have hc : IsClopen (Set.range j.left) :=
    ⟨j.left.isClosedEmbedding.isClosed_range,j.left.isOpenEmbedding.isOpen_range⟩
  have hp := hc.preimage f.left.continuous
  have hn : (f.left ⁻¹' Set.range j.left).Nonempty := by
    refine ⟨η[X].left (IsLocalRing.closedPoint k),η[H].left (IsLocalRing.closedPoint k),?_⟩
    exact congrArg (fun a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G =>
      a.left (IsLocalRing.closedPoint k))
      ((IsMonHom.one_hom j).trans (IsMonHom.one_hom f).symm)
  rintro y ⟨x,rfl⟩
  have hu := hp.eq_univ hn
  have hx : x ∈ f.left ⁻¹' Set.range j.left := by rw [hu]; trivial
  exact hx

/-- Whole base-scheme factor through the open subgroup. -/
def factor : X ⟶ H :=
  Over.homMk (IsOpenImmersion.lift j.left f.left (range_subset j f)) (by
    have hj : j.left ≫ G.hom = H.hom := j.w
    rw [← hj,← Category.assoc,IsOpenImmersion.lift_fac]
    exact f.w)

theorem factor_triangle : factor j f ≫ j = f := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

/-- True subgroup monomorphism reflects both entire factor group diagrams. -/
theorem factor_isMonHom : IsMonHom (factor j f) := by
  constructor
  · apply (cancel_mono j).mp
    rw [Category.assoc,factor_triangle,IsMonHom.one_hom,IsMonHom.one_hom]
  · apply (cancel_mono j).mp
    calc
      (μ[X] ≫ factor j f) ≫ j = μ[X] ≫ f := by rw [Category.assoc,factor_triangle]
      _ = (f ⊗ₘ f) ≫ μ[G] := IsMonHom.mul_hom f
      _ = ((factor j f ⊗ₘ factor j f) ≫ μ[H]) ≫ j := by
        rw [Category.assoc,IsMonHom.mul_hom j,← Category.assoc,tensorHom_comp_tensorHom,factor_triangle]

/-- Whole triangle uniquely determines the scheme factor. -/
theorem factor_unique (g : X ⟶ H) (hg : g ≫ j = f) : g = factor j f := by
  apply (cancel_mono j).mp
  rw [hg,factor_triangle]

end LocalDensityMass.ConnectedOpenSubgroup
