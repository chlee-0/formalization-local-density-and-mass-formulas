import LocalDensityMass.Foundations.Representations.RepresentationFieldAction
import LocalDensityMass.Foundations.GroupSchemes.CommutatorConjugationAutomorphism
import LocalDensityMass.Foundations.Representations.RepresentationRestriction
import LocalDensityMass.Lattice.RepresentationCharacterWeights

/-! Milne16.30:normal-conjugation transport on same derived quotient. -/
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
local instance transportGroup : GrpObj (closureObject G) := closureGroup G
local instance transportInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance transportAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance transportCoalgebra : Coalgebra k (coordinateRing (closureObject G)) :=
  representationCoordinateCoalgebra _

/-- The base-field constant is its extension to every scalar algebra. -/
theorem constantPoint_affine (T : Type u) [CommRing T] [Algebra k T]
    (g : affine (A := k) k ⟶ G) :
    constantPoint G (affine (A := k) T) g = affineMap (Algebra.ofId k T) ≫ g := by
  have he : CartesianMonoidalCategory.toUnit (affine (A := k) T) ≫
      (ConnectedOpenGroupImage.baseIso (k := k)).inv = affineMap (Algebra.ofId k T) := by
    apply (cancel_mono (ConnectedOpenGroupImage.baseIso (k := k)).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact CartesianMonoidalCategory.toUnit_unique _ _
  change _ ≫ _ ≫ g = _
  rw [← Category.assoc,he]

/-- Normality gives the entire operator-reordering point equation. -/
theorem conjugation_reorder (T : Type u) [CommRing T] [Algebra k T]
    (g : affine (A := k) k ⟶ G) (p : affine (A := k) T ⟶ closureObject G) :
    (p ≫ closureInclusion G) * (affineMap (Algebra.ofId k T) ≫ g) =
      (affineMap (Algebra.ofId k T) ≫ g) *
        ((p ≫ conjugationBy G g⁻¹) ≫ closureInclusion G) := by
  rw [conjugationBy_points,constantPoint_inv,constantPoint_affine]
  group

/-- Whole coaction transport of every eigenvector. The coefficient
is pullback by conjugation with g^-1. It is not an input character. -/
theorem conjugation_pure_coaction
    (g : affine (A := k) k ⟶ G) (v : V) (a : coordinateRing (closureObject G))
    (hv : coaction _ b (restrictRepresentation b r (closureInclusion G)) v = v ⊗ₜ[k] a) :
    coaction _ b (restrictRepresentation b r (closureInclusion G)) (fieldOperators G b r g v) =
      fieldOperators G b r g v ⊗ₜ[k] (NaiveOrthogonal.globalPullback (conjugationBy G g⁻¹)) a := by
  let T := coordinateRing (closureObject G)
  let p := universalPoint (closureObject G)
  let f := NaiveOrthogonal.globalPullback (conjugationBy G g⁻¹)
  have hc : AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
      ((p ≫ conjugationBy G g⁻¹) ≫ (ComponentAffine.globalIso (closureObject G)).hom) = f := by
    rw [Category.assoc]
    change AffineEtaleReduction.coordinates _ ((ComponentAffine.globalIso _).inv ≫ _ ≫ _) = _
    rw [← AffineFieldFlat.coordinate_expression,coordinates_affineMap]
  have he := pure_coaction_evaluate (closureObject G) b
    (restrictRepresentation b r (closureInclusion G)) v a hv T (p ≫ conjugationBy G g⁻¹) 1
  rw [restrictRepresentation_operators,hc,one_mul] at he
  let O := operators G b r T
  let gT : affine (A := k) T ⟶ G := affineMap (Algebra.ofId k T) ≫ g
  let e : affine (A := k) T ⟶ G := p ≫ closureInclusion G
  let q : affine (A := k) T ⟶ G := (p ≫ conjugationBy G g⁻¹) ≫ closureInclusion G
  have hr : O e (1 ⊗ₜ[k] fieldOperators G b r g v) = f a ⊗ₜ[k] fieldOperators G b r g v := by
    calc
      _ = O e (O gT (1 ⊗ₜ[k] v)) :=
        congrArg (O e) (fieldOperators_scalar G b r T g v 1).symm
      _ = O (e * gT) (1 ⊗ₜ[k] v) :=
        (LinearMap.congr_fun (O.map_mul e gT) (1 ⊗ₜ[k] v)).symm
      _ = O (gT * q) (1 ⊗ₜ[k] v) :=
        congrArg (fun z => O z (1 ⊗ₜ[k] v)) (conjugation_reorder G T g p)
      _ = O gT (O q (1 ⊗ₜ[k] v)) :=
        LinearMap.congr_fun (O.map_mul gT q) (1 ⊗ₜ[k] v)
      _ = O gT (f a ⊗ₜ[k] v) := congrArg (O gT) he
      _ = _ := fieldOperators_scalar G b r T g v (f a)
  apply (TensorProduct.comm k V T).injective
  change (TensorProduct.comm k V T)
    (coaction _ b (restrictRepresentation b r (closureInclusion G)) (fieldOperators G b r g v)) = _
  have ho : operators (closureObject G) b (restrictRepresentation b r (closureInclusion G)) T p =
      operators G b r T (p ≫ closureInclusion G) := restrictRepresentation_operators b r _ T p
  have hid : AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
      (p ≫ (ComponentAffine.globalIso (closureObject G)).hom) = AlgHom.id k T := by
    change AffineEtaleReduction.coordinates _ ((ComponentAffine.globalIso _).inv ≫ _) = _
    rw [Iso.inv_hom_id]
    exact AffineGroupCoalgebra.coordinates_id _
  have hu := coaction_evaluate (closureObject G) b
    (restrictRepresentation b r (closureInclusion G)) p (fieldOperators G b r g v)
  rw [hid,ho] at hu
  have hi (z : V ⊗[k] coordinateRing (closureObject G)) :
      TensorProduct.map LinearMap.id (AlgHom.id k T).toLinearMap z = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul v a => rfl
  rw [hi] at hu
  simpa only [TensorProduct.comm_tmul] using hu.trans hr
end LocalDensityMass.CommutatorWords
