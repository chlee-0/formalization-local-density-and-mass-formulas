import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre
import Mathlib.Algebra.Group.Commutator

/-! Commutator morphisms and their complete test-map and unit equations.
No commutator-generated subgroup or centre factor is assumed. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.GroupCommutatorFamily
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- The genuine commutator morphism on the whole scheme product. -/
def commutator : G ⊗ G ⟶ G := ⁅fst G G, snd G G⁆

/-- Precomposition preserves the entire commutator, on arbitrary tests. -/
theorem precomp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p q : Y ⟶ G) : f ≫ ⁅p,q⁆ = ⁅f ≫ p,f ≫ q⁆ := by
  simp only [commutatorElement_def,MonObj.comp_mul,GrpObj.comp_inv]

/-- Both projections recover the test-point commutator. -/
theorem commutator_lift (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G) :
    lift p q ≫ commutator G = ⁅p,q⁆ := by
  rw [commutator,precomp,lift_fst,lift_snd]

/-- A point over ANY base-scheme produces its relative
commutator family. This includes geometric parameters without replacing them
by base-field rational points. -/
def parameterFamily {T : Over (NaiveOrthogonal.Base (A := k))} (a : T ⟶ G) : T ⊗ G ⟶ G :=
  ⁅snd T G,fst T G ≫ a⁆

/-- Both relative projections, on every further scheme test. -/
theorem parameterFamily_point {T : Over (NaiveOrthogonal.Base (A := k))} (a : T ⟶ G)
    (X : Over (NaiveOrthogonal.Base (A := k))) (b : X ⟶ T) (p : X ⟶ G) :
    lift b p ≫ parameterFamily G a = ⁅p,b ≫ a⁆ := by
  rw [parameterFamily,precomp,lift_snd,← Category.assoc,lift_fst]

/-- The relative unit section anchors the entire family. -/
theorem parameterFamily_unit {T : Over (NaiveOrthogonal.Base (A := k))} (a : T ⟶ G) :
    lift (𝟙 T) (1 : T ⟶ G) ≫ parameterFamily G a = 1 := by
  rw [parameterFamily_point]
  simp only [commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel]

/-- The whole parameter square commutes under every further scheme map,
with both product projections retained. -/
theorem parameterFamily_baseChange {T S : Over (NaiveOrthogonal.Base (A := k))}
    (a : T ⟶ G) (f : S ⟶ T) :
    (f ⊗ₘ 𝟙 G) ≫ parameterFamily G a = parameterFamily G (f ≫ a) := by
  rw [parameterFamily,precomp,tensorHom_snd,Category.comp_id,← Category.assoc,tensorHom_fst]
  rfl

/-- A base-point gives its constant family on every test. -/
def constant (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (X : Over (NaiveOrthogonal.Base (A := k))) : X ⟶ G := toUnit X ≫ a

theorem constant_natural (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y) :
    f ≫ constant G a Y = constant G a X := by
  unfold constant
  rw [← Category.assoc]
  congr 1
  exact Subsingleton.elim _ _

/-- The varying-first, fixed-second commutator family. -/
def family (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) : G ⟶ G :=
  ⁅𝟙 G,constant G a G⁆

/-- Every scheme point evaluates the same family, including nonaffine,
nonreduced and nonflat tests. -/
theorem family_point (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ family G a = ⁅p,constant G a X⁆ := by
  rw [family,precomp,Category.comp_id,constant_natural]

/-- The family is obtained from the whole product morphism. -/
theorem family_product (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    lift (𝟙 G) (constant G a G) ≫ commutator G = family G a :=
  commutator_lift G G _ _

/-- Its unit value is the group unit, without group-hom
preservation by this family. -/
theorem family_unit (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    η[G] ≫ family G a = 1 := by
  rw [family_point,MonObj.one_eq_one]
  simp only [commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel]

/-- Both axes of the full commutator morphism have unit value. -/
theorem commutator_one_left (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ G) :
    lift 1 q ≫ commutator G = 1 := by
  rw [commutator_lift]
  simp only [commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel]

theorem commutator_one_right (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    lift p 1 ≫ commutator G = 1 := by
  rw [commutator_lift]
  simp only [commutatorElement_def,mul_one,inv_one,mul_inv_cancel]

/-- Unit preservation alone gives the entire Gamma counit equation;
no IsMonHom assumption is imposed on the family. -/
theorem counit_of_unit [IsAffine G.left]
    {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsAffine H.left]
    (f : G ⟶ H) (hu : η[G] ≫ f = η[H]) :
    (GroupGammaUnitFibre.counit G).comp (NaiveOrthogonal.globalPullback f) =
      GroupGammaUnitFibre.counit H := by
  let φ : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶
      CommRingCat.of (NaiveOrthogonal.globalRing G) :=
    CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom
  let cG : CommRingCat.of (NaiveOrthogonal.globalRing G) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (GroupGammaUnitFibre.counit G).toRingHom
  let cH : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (GroupGammaUnitFibre.counit H).toRingHom
  have hunit : η[G].left ≫ f.left = η[H].left :=
    congrArg (fun z => z.left) hu
  have hφ : G.left.isoSpec.hom ≫ Spec.map φ = f.left ≫ H.left.isoSpec.hom :=
    Scheme.isoSpec_hom_naturality f.left
  have h : Spec.map (φ ≫ cG) = Spec.map cH := by
    rw [Spec.map_comp]
    change Spec.map cG ≫ Spec.map φ = Spec.map cH
    rw [GroupGammaUnitFibre.counit_spec,GroupGammaUnitFibre.counit_spec,Category.assoc,
      hφ,← Category.assoc,hunit]
  have hh : φ ≫ cG = cH := Spec.map_injective h
  apply AlgHom.ext
  intro r
  exact congrArg (fun z : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶ CommRingCat.of k => z r) hh

/-- Every coefficient of the commutator family is fixed at the
augmentation, including coefficients invisible on field points. -/
theorem family_counit [IsAffine G.left]
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    (GroupGammaUnitFibre.counit G).comp (NaiveOrthogonal.globalPullback (family G a)) =
      GroupGammaUnitFibre.counit G :=
  counit_of_unit G (family G a) (by
    simpa only [MonObj.one_eq_one] using family_unit G a)

end LocalDensityMass.GroupCommutatorFamily
