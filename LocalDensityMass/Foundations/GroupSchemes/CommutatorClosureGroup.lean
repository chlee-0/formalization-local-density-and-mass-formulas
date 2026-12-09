import LocalDensityMass.Foundations.FlatDescent.CommutatorClosureOperationDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Closed normal group structure on the same word quotient.
All scheme-test groups are represented,including nonaffine/nonreduced tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local instance closureMono : Mono (closureInclusion G) := by
  letI := closure_closed G
  exact Over.mono_of_mono_left _

/-- The inclusion image on every scheme is an subgroup,from the
proved full operation triangles. No image-group or subgroup premise. -/
def closurePointSubgroup (X : Over (NaiveOrthogonal.Base (A := k))) : Subgroup (X ⟶ G) where
  carrier := Set.range (fun q : X ⟶ closureObject G => q ≫ closureInclusion G)
  one_mem' := ⟨toUnit X ≫ wordFactor G 0,by
    change (toUnit X ≫ wordFactor G 0) ≫ closureInclusion G = 1
    rw [Category.assoc,wordFactor_triangle]
    exact MonObj.comp_one _⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    refine ⟨lift p q ≫ closureMultiply G,?_⟩
    change (lift p q ≫ closureMultiply G) ≫ closureInclusion G =
      (p ≫ closureInclusion G) * (q ≫ closureInclusion G)
    rw [Category.assoc,closureMultiply_triangle,MonObj.comp_mul,
      ← Category.assoc,← Category.assoc,lift_fst,lift_snd]
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    refine ⟨p ≫ closureInverse G,?_⟩
    change (p ≫ closureInverse G) ≫ closureInclusion G = (p ≫ closureInclusion G)⁻¹
    rw [Category.assoc,closureInverse_triangle,GrpObj.comp_inv]

/-- Precomposition preserves these subgroup images. -/
def closurePointMap {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y) :
    closurePointSubgroup G Y →* closurePointSubgroup G X where
  toFun p := ⟨f ≫ p.val,by
    obtain ⟨q,hq⟩ := p.property
    change q ≫ closureInclusion G = p.val at hq
    refine ⟨f ≫ q,?_⟩
    change (f ≫ q) ≫ closureInclusion G = f ≫ p.val
    rw [Category.assoc,hq]⟩
  map_one' := Subtype.ext (MonObj.comp_one f)
  map_mul' p q := Subtype.ext (MonObj.comp_mul f p.val q.val)

def closurePointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (closurePointSubgroup G X.unop)
  map f := GrpCat.ofHom (closurePointMap G f.unop)
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.id_comp _)
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.assoc _ _ _)

/-- Mono of the closed inclusion gives both inverse point comparisons. -/
def closurePointsEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ closureObject G) ≃ closurePointSubgroup G X where
  toFun p := ⟨p ≫ closureInclusion G,⟨p,rfl⟩⟩
  invFun p := Classical.choose p.property
  left_inv p := (cancel_mono (closureInclusion G)).mp (Classical.choose_spec
    (show p ≫ closureInclusion G ∈ closurePointSubgroup G X from ⟨p,rfl⟩))
  right_inv p := Subtype.ext (Classical.choose_spec p.property)

def closureRepresented : (closurePointPresheaf G ⋙ forget GrpCat).RepresentableBy (closureObject G) where
  homEquiv := closurePointsEquiv G _
  homEquiv_comp f g := Subtype.ext (Category.assoc _ _ _)

/-- Categorical group on same Spec(R/I), with no supplied operation laws. -/
def closureGroup : GrpObj (closureObject G) :=
  GrpObj.ofRepresentableBy _ (closurePointPresheaf G) (closureRepresented G)
local instance actualClosureGroup : GrpObj (closureObject G) := closureGroup G

/-- Every scheme recovers the subgroup of G points. -/
def closurePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ closureObject G) ≃* closurePointSubgroup G X where
  toEquiv := closurePointsEquiv G X
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (closurePointPresheaf G)
    (closureRepresented G)).hom.app (op X)).hom.map_mul

/-- Both whole group diagrams for the closed inclusion. -/
theorem closureInclusion_isMonHom : IsMonHom (closureInclusion G) := by
  apply ProductGroup.isMonHom_of_points
  · intro X
    exact congrArg Subtype.val (closurePointsMulEquiv G X).map_one
  · intro X p q
    exact congrArg Subtype.val ((closurePointsMulEquiv G X).map_mul p q)
local instance actualClosureInclusionGroup : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G

/-- The constructed product retains the categorical multiplication. -/
theorem closureMultiply_eq : closureMultiply G = μ[closureObject G] := by
  apply (cancel_mono (closureInclusion G)).mp
  rw [closureMultiply_triangle]
  have h := MonObj.mul_comp (fst (closureObject G) (closureObject G))
    (snd (closureObject G) (closureObject G)) (closureInclusion G)
  simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp] using h.symm

theorem closureInverse_eq : closureInverse G = ι[closureObject G] := by
  apply (cancel_mono (closureInclusion G)).mp
  rw [closureInverse_triangle]
  exact (GrpObj.inv_hom (closureInclusion G)).symm

/-- Conjugation on every scheme,including nonaffine/nonreduced tests. -/
theorem closure_conjugation_allScheme (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ G) (c : X ⟶ closureObject G) :
    (lift g c ≫ closureConjugation G) ≫ closureInclusion G =
      g * (c ≫ closureInclusion G) * g⁻¹ := by
  rw [Category.assoc,closureConjugation_triangle,MonObj.comp_mul,MonObj.comp_mul,
    GrpObj.comp_inv,lift_fst,← Category.assoc,lift_snd]

/-- Universally normal range on every scheme test. -/
theorem closure_normal_allScheme (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (closureInclusion G) X).range.Normal := by
  constructor
  intro x hx g
  obtain ⟨c,hc⟩ := hx
  change c ≫ closureInclusion G = x at hc
  exact ⟨lift g c ≫ closureConjugation G,by
    change (lift g c ≫ closureConjugation G) ≫ closureInclusion G = g * x * g⁻¹
    rw [closure_conjugation_allScheme,hc]⟩

/-- Derived Smoothness uses group structure and reduced affineFT geometry. -/
theorem closure_smooth : Smooth (closureObject G).hom := by
  letI := (closure_geometry G).1
  letI := (closure_geometry G).2.1
  letI := (closure_geometry G).2.2
  exact AffineReducedField.smooth (closureObject G)

theorem closure_connected : ConnectedSpace (closureObject G).left := by
  letI := closure_integral G
  infer_instance
end LocalDensityMass.CommutatorWords
