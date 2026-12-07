import LocalDensityMass.Foundations.GroupSchemes.CommutatorClosureGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic

/-! Base-field inner automorphisms on same commutator quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local instance actualConjugationGroup : GrpObj (closureObject G) := closureGroup G
local instance actualConjugationInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance actualConjugationMono : Mono (closureInclusion G) := by
  letI := closure_closed G
  exact Over.mono_of_mono_left _

/-- Base-field point as a constant on every scheme test. -/
def constantPoint (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : AffineEtaleReduction.affine (A := k) k ⟶ G) : X ⟶ G :=
  toUnit X ≫ (ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ g

theorem constantPoint_natural {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    f ≫ constantPoint G Y g = constantPoint G X g := by
  simp only [constantPoint,comp_toUnit_assoc]

theorem constantPoint_inv (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    constantPoint G X g⁻¹ = (constantPoint G X g)⁻¹ := by
  simp only [constantPoint,GrpObj.comp_inv]

/-- Specialization of universal conjugation,retaining same old C. -/
def conjugationBy (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    closureObject G ⟶ closureObject G :=
  lift (constantPoint G (closureObject G) g) (𝟙 _) ≫ closureConjugation G

/-- Every test point retains the whole ambient conjugation triangle. -/
theorem conjugationBy_points (g : AffineEtaleReduction.affine (A := k) k ⟶ G)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ closureObject G) :
    (p ≫ conjugationBy G g) ≫ closureInclusion G =
      constantPoint G X g * (p ≫ closureInclusion G) * (constantPoint G X g)⁻¹ := by
  change (p ≫ (lift _ _ ≫ closureConjugation G)) ≫ closureInclusion G = _
  rw [← Category.assoc,comp_lift,constantPoint_natural,Category.comp_id]
  exact closure_conjugation_allScheme G X _ p

/-- Inclusion reflects both whole group-map diagrams. -/
theorem conjugationBy_isMonHom (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    IsMonHom (conjugationBy G g) := by
  apply ProductGroup.isMonHom_of_points
  · intro X
    apply (cancel_mono (closureInclusion G)).mp
    rw [conjugationBy_points,MonObj.one_comp]
    simp
  · intro X p q
    apply (cancel_mono (closureInclusion G)).mp
    rw [conjugationBy_points,MonObj.mul_comp,MonObj.mul_comp,
      conjugationBy_points,conjugationBy_points]
    group

/-- Both inverse diagrams use inverse base-field points. -/
theorem conjugationBy_inv (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    conjugationBy G g ≫ conjugationBy G g⁻¹ = 𝟙 _ := by
  apply (cancel_mono (closureInclusion G)).mp
  rw [conjugationBy_points,constantPoint_inv,
    show conjugationBy G g ≫ closureInclusion G = _ from
      by simpa using conjugationBy_points G g (closureObject G) (𝟙 _),Category.id_comp]
  group

/-- Scheme automorphism of same C, not merely a permutation of reduced points. -/
def conjugationIso (g : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    closureObject G ≅ closureObject G where
  hom := conjugationBy G g
  inv := conjugationBy G g⁻¹
  hom_inv_id := conjugationBy_inv G g
  inv_hom_id := by simpa only [inv_inv] using conjugationBy_inv G g⁻¹
end LocalDensityMass.CommutatorWords
