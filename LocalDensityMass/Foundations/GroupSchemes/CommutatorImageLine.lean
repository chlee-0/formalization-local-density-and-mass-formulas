import LocalDensityMass.Foundations.Representations.CommutatorCharacterTrivial
import LocalDensityMass.Foundations.Representations.RepresentationImageLine

/-! Same simple-case representation with an occurring derived weight
has an ambient character line and dimension1. Weight existence
and general Lie--Kolchin induction remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance imageAmbientCoordinates : GrpObj (affine (A := k) (coordinateRing G)) :=
  AffineFieldFlat.coordinateGroup G
local instance imageDerivedGroup : GrpObj (closureObject G) := closureGroup G
local instance imageDerivedAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance imageDerivedCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
variable (hsimple : ∀ S : Submodule k V,CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
  (a : derivedWeights G b r)
include hsimple a

/-- Derived triviality gives symmetry on the ambient coaction image. -/
theorem simple_ambient_coaction_symmetry (v : V) :
    TensorProduct.map LinearMap.id (TensorProduct.comm k (coordinateRing G) (coordinateRing G)).toLinearMap
      (TensorProduct.map LinearMap.id (comultiplication (A := k) (coordinateRing G)).toLinearMap (coaction G b r v)) =
      TensorProduct.map LinearMap.id (comultiplication (A := k) (coordinateRing G)).toLinearMap (coaction G b r v) :=
  image_coaction_symmetry b G r (simple_ambient_operators_commute G b r hsimple a) v

/-- All dual functionals commute, not merely algebra-point evaluations. -/
theorem simple_ambient_dual_actions_commute (φ ψ : coordinateRing G →ₗ[k] k) :
    Commute (CocommutativeComodule.action (coaction G b r) φ)
      (CocommutativeComodule.action (coaction G b r) ψ) :=
  image_dual_actions_commute b G r (simple_ambient_operators_commute G b r hsimple a) φ ψ

/-- A nonzero ambient character vector is OUTPUT from the derived weight. -/
theorem simple_exists_ambient_character_line :
    ∃ v : V, ∃ c : coordinateRing G,v ≠ 0 ∧ coaction G b r v = v ⊗ₜ[k] c ∧
      comultiplication (A := k) (coordinateRing G) c = c ⊗ₜ[k] c ∧
      counit (A := k) (coordinateRing G) c = 1 := by
  obtain ⟨v,_,hv⟩ := (Submodule.ne_bot_iff _).mp a.property
  letI : Nontrivial V := ⟨⟨v,0,hv⟩⟩
  exact image_exists_character_line b G r (simple_ambient_operators_commute G b r hsimple a)

/-- The produced ambient line retains every scalar-algebra action equation. -/
theorem simple_exists_ambient_all_scalar_line :
    ∃ v : V, ∃ c : coordinateRing G,v ≠ 0 ∧ coaction G b r v = v ⊗ₜ[k] c ∧
      comultiplication (A := k) (coordinateRing G) c = c ⊗ₜ[k] c ∧
      counit (A := k) (coordinateRing G) c = 1 ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (p : affine (A := k) T ⟶ G) (t : T),operators G b r T p (t ⊗ₜ[k] v) =
          (t * AffineEtaleReduction.coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom) c) ⊗ₜ[k] v := by
  obtain ⟨v,c,hv,ha,hd,he⟩ := simple_exists_ambient_character_line G b r hsimple a
  exact ⟨v,c,hv,ha,hd,he,pure_coaction_evaluate G b r v c ha⟩

/-- Exact simple dimension1 conclusion with explicit simplicity/derived occurrence. -/
theorem simple_finrank_eq_one : Module.finrank k V = 1 := by
  obtain ⟨v,_,hv⟩ := (Submodule.ne_bot_iff _).mp a.property
  letI : Nontrivial V := ⟨⟨v,0,hv⟩⟩
  exact image_simple_finrank b G r (simple_ambient_operators_commute G b r hsimple a) hsimple

/-- The same finite basis has index1. -/
theorem simple_basis_dimension_eq_one : n = 1 := by
  have h := simple_finrank_eq_one G b r hsimple a
  rwa [Module.finrank_eq_card_basis b,Fintype.card_fin] at h
end LocalDensityMass.CommutatorWords
