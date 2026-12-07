import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementarySkewPolynomial
import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductFactor

/-! Milne14.55 at the same constructed positive-dimensional U-circ: the finite Ga-product classification produces a closed central Ga. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
variable [Smooth G.hom]
  [hconn : ConnectedSpace (geometricCoordinateObject G (AlgebraicClosure κ)).left]
include hconn
local instance centralGaE : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance centralGaGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

include hG in
/-- Positive U forces positive rank of every finite-product
scheme comparison. No rank or nonzero-basis certificate is supplied. -/
theorem centralAdditiveProduct_positive_rank
    (hU : 0 < topologicalKrullDim (G).left)
    {n : ℕ} (e : centralElementaryObject G ≅
      FiniteAdditiveProductCoordinates.object κ n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst n
  apply centralElementary_identity_ne_one G hG hU
  apply (cancel_mono e.hom).mp
  exact FiniteAdditiveProductFactor.empty_hom_ext κ _ _

include hG in
/-- Same constructed E chooses its nonempty product classification, factor inclusion and retraction. All maps preserve the groups. -/
theorem central_exists_split_Ga
    (hU : 0 < topologicalKrullDim (G).left) :
    ∃ i : AdditiveGroupScheme.object κ ⟶ centralElementaryObject G,
    ∃ r : centralElementaryObject G ⟶ AdditiveGroupScheme.object κ,
      IsMonHom i ∧ IsMonHom r ∧ IsClosedImmersion i.left ∧ i ≫ r = 𝟙 _ := by
  obtain ⟨n,e,he⟩ := central_exists_additiveProduct_group_iso G hG
  letI target : GrpObj (FiniteAdditiveProductCoordinates.object κ n) :=
    ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ n)
  letI : IsMonHom e.hom := he.1
  letI : IsMonHom e.inv := he.2
  have hn := centralAdditiveProduct_positive_rank G hG hU e
  let j : Fin n := ⟨0,hn⟩
  let s := FiniteAdditiveProductFactor.inclusion κ j
  let p := Pi.π (FiniteAdditiveProductCoordinates.factors κ n) j
  letI : IsMonHom s := FiniteAdditiveProductFactor.inclusion_isMonHom κ j
  letI : IsMonHom p := ProductGroup.projection_isMonHom _ j
  letI : IsClosedImmersion s.left := FiniteAdditiveProductFactor.inclusion_closed κ j
  refine ⟨s ≫ e.inv,e.hom ≫ p,inferInstance,inferInstance,?_,?_⟩
  · change IsClosedImmersion (s.left ≫ e.inv.left)
    infer_instance
  · calc
      (s ≫ e.inv) ≫ (e.hom ≫ p) = s ≫ (e.inv ≫ e.hom) ≫ p := by
        simp only [Category.assoc]
      _ = s ≫ p := by rw [e.inv_hom_id,Category.id_comp]
      _ = 𝟙 _ := FiniteAdditiveProductFactor.retraction κ j

include hG in
/-- The closed inclusion into U-circ is universally central on
every scheme test and after every further morphism. No point-density shortcut. -/
theorem central_exists_central_Ga
    (hU : 0 < topologicalKrullDim (G).left) :
    ∃ i : AdditiveGroupScheme.object κ ⟶ G,
      IsMonHom i ∧ IsClosedImmersion i.left ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ AdditiveGroupScheme.object κ)
        (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
        (q : Y ⟶ G), Commute (f ≫ (p ≫ i)) q := by
  obtain ⟨s,r,hs,hr,hclosed,hsr⟩ := central_exists_split_Ga G hG hU
  let j := centralElementaryInclusion G
  letI : IsMonHom s := hs
  letI : IsMonHom j := centralElementaryInclusion_isMonHom G
  letI : IsClosedImmersion s.left := hclosed
  letI : IsClosedImmersion j.left := centralElementaryInclusion_closed G
  refine ⟨s ≫ j,inferInstance,?_,?_⟩
  · change IsClosedImmersion (s.left ≫ j.left)
    infer_instance
  · intro X p Y f q
    simpa only [Category.assoc] using
      centralElementary_universallyCentral G X (p ≫ s) Y f q

end LocalDensityMass.AffineCenter
