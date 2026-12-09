import LocalDensityMass.Lattice.CommutatorConnectedWeights
import LocalDensityMass.Foundations.AffineGeometry.Points.CommutatorGeometricPoints
import LocalDensityMass.Invariants.RepresentationDeterminant
import LocalDensityMass.Foundations.FlagVarieties.AffineBorelExistence

/-! Actual6.20b commutator points cancel the same determinant.
Explicit whole-subspace simplicity gives a positive power of same C character. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance powerCharacterGroup : GrpObj (closureObject G) := closureGroup G
local instance powerCharacterInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance powerCharacterAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance powerCharacterCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)
local notation "P" => affine (A := k) k
local notation "U" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))

/-- Terminal-to-base-field test conversion retains group multiplication. -/
def fieldTestPoints : (U ⟶ G) →* (P ⟶ G) where
  toFun p := (ComponentAffine.sameFieldTestIso (k := k)).hom ≫ p
  map_one' := MonObj.comp_one _
  map_mul' p q := MonObj.comp_mul _ p q

/-- Same entire commutator-point range has determinant1 under representation. -/
theorem closure_determinant_eq_one (p : P ⟶ closureObject G) :
    determinantPoints G b r (p ≫ closureInclusion G) = 1 := by
  let q : U ⟶ closureObject G := (ComponentAffine.sameFieldTestIso (k := k)).inv ≫ p
  have hq : q ≫ closureInclusion G ∈ _root_.commutator (U ⟶ G) := by
    rw [← closure_points_eq_commutator G]
    exact ⟨q,rfl⟩
  let d := (determinantPoints G b r).comp (fieldTestPoints G)
  have hd := Abelianization.commutator_subset_ker d hq
  change determinantPoints G b r
    ((ComponentAffine.sameFieldTestIso (k := k)).hom ≫ (q ≫ closureInclusion G)) = 1 at hd
  simpa only [q,← Category.assoc,Iso.hom_inv_id,Category.id_comp] using hd

/-- A genuinely occurring whole weight forces the basis dimension positive. -/
theorem dimension_pos_of_weight (a : derivedWeights G b r) : 0 < n := by
  by_contra hn
  have he : n = 0 := by omega
  obtain ⟨v,_,hv⟩ := (Submodule.ne_bot_iff _).mp a.property
  apply hv
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  exact False.elim (by have hi := i.isLt; omega)

/-- In the explicit simple case, the C character has the dimension exponent. -/
theorem simple_character_point_pow
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (p : P ⟶ closureObject G) :
    (AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
      (p ≫ (ComponentAffine.globalIso (closureObject G)).hom) a.val.val)^n = 1 := by
  let c := AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
    (p ≫ (ComponentAffine.globalIso (closureObject G)).hom) a.val.val
  have hop (v : V) : fieldOperators (closureObject G) b ρ p v = c • v := by
    have h := simple_derivedWeight_all_scalar G b r hsimple a v k p 1
    rw [fieldOperators_tmul] at h
    have he := congrArg (TensorProduct.lid k V) h
    simpa only [TensorProduct.lid_tmul,one_smul,one_mul] using he
  have hd := determinant_of_scalar (closureObject G) b ρ p c hop
  rw [restrictRepresentation_determinant,closure_determinant_eq_one] at hd
  exact hd.symm

/-- Every full algebra point gives the same power before whole coordinate detection. -/
theorem simple_character_algebra_point_pow
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (ε : coordinateRing (closureObject G) →ₐ[k] k) :
    (ε a.val.val)^n = 1 := by
  let p := affineMap ε ≫ (ComponentAffine.globalIso (closureObject G)).inv
  have h := simple_character_point_pow G b r hsimple a p
  have he : AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
      (p ≫ (ComponentAffine.globalIso (closureObject G)).hom) = ε := by
    simp only [p,Category.assoc,Iso.inv_hom_id,Category.comp_id,coordinates_affineMap]
  rwa [he] at h
end LocalDensityMass.CommutatorWords
