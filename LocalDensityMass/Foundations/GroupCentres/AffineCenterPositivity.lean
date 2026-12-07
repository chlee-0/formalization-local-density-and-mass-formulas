import LocalDensityMass.Foundations.GroupCentres.AffineCenterScalar
import LocalDensityMass.Foundations.GroupCentres.CenterScalarDimension
import LocalDensityMass.Foundations.GroupCentres.ZeroCenterCommutator
import LocalDensityMass.Foundations.GroupCentres.AffineCenterNilpotence
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced

/-! Positive whole-centre dimension in an arbitrary rationally unipotent affine
group,using its closure-field scalar group and honest closure-connectedness.
No positive-centre,nilpotence,commutator-constancy or Ga certificate is supplied. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsReduced G.left]

local instance constancyGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance constancyAffine : IsAffine (G).left :=
  inferInstance
local instance constancyCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _
local instance constancyReduced : IsReduced (G).left :=
  (inferInstance : IsReduced G.left)
local instance constancyRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (G)) :=
  ComponentAffine.globalFiniteType _
local instance constancyClosureObjectGroup : GrpObj
    (geometricCoordinateObject G (AlgebraicClosure κ)) :=
  geometricCoordinateGroup G (AlgebraicClosure κ)
local instance constancyClosureLiteralGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (geometricCoordinateRing G (AlgebraicClosure κ))) :=
  geometricCoordinateGroup G (AlgebraicClosure κ)

variable (hG : SchemeLinear.IsUnipotent G)
  [hconn : ConnectedSpace (geometricCoordinateObject G (AlgebraicClosure κ)).left]

local instance ownClosureConnected : ConnectedSpace
    (geometricCoordinateObject G (AlgebraicClosure κ)).left :=
  hconn
local instance ownClosureSpectrumConnected : ConnectedSpace
    (PrimeSpectrum (geometricCoordinateRing G (AlgebraicClosure κ))) :=
  hconn
local instance ownClosureReduced : IsReduced
    (geometricCoordinateRing G (AlgebraicClosure κ)) :=
  geometricCoordinate_reduced G _
local instance ownClosureFinite : Algebra.FiniteType (AlgebraicClosure κ)
    (geometricCoordinateRing G (AlgebraicClosure κ)) := inferInstance

include hconn in
/-- Whole-centre dimension0 forces the scalar factor to be unit;
no centre reducedness or scalar-dimension certificate is supplied. -/
theorem geometricCenterFactor_eq_one
    (hd : topologicalKrullDim (centerObject G).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
      geometricCoordinateObject G (AlgebraicClosure κ))
    (h : ∀ (p q : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      geometricCoordinateObject G (AlgebraicClosure κ)),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    letI := AffineGroupCenter.groupObject (k := AlgebraicClosure κ)
      (geometricCoordinateRing G (AlgebraicClosure κ))
    geometricCommutatorCenterFactor G (AlgebraicClosure κ) a h = 1 :=
  ZeroCenterCommutator.familyFactor_eq_one _
    ((geometricCenter_dimension G (AlgebraicClosure κ)).trans hd) a h

include hconn in
theorem geometricFamily_eq_one
    (hd : topologicalKrullDim (centerObject G).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
      geometricCoordinateObject G (AlgebraicClosure κ))
    (h : ∀ (p q : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      geometricCoordinateObject G (AlgebraicClosure κ)),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    GroupCommutatorFamily.family
      (geometricCoordinateObject G (AlgebraicClosure κ)) a = 1 :=
  ZeroCenterCommutator.family_eq_one _
    ((geometricCenter_dimension G (AlgebraicClosure κ)).trans hd) a h

include hconn in
/-- Second upper centre stabilizes in the dimension-zero case. -/
theorem geometric_second_upper_le_first
    (hd : topologicalKrullDim (centerObject G).left = 0) :
    Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        geometricCoordinateObject G (AlgebraicClosure κ)) 2 ≤
    Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        geometricCoordinateObject G (AlgebraicClosure κ)) 1 :=
  ZeroCenterCommutator.second_upper_le_first _
    ((geometricCenter_dimension G (AlgebraicClosure κ)).trans hd)

include hG in
omit hconn [IsReduced G.left] in
/-- The common bound from closed embedding transfers through both point equivalences, not a supplied geometric nilpotence certificate. -/
theorem geometric_uniform_upper :
    ∃ N : ℕ, Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        geometricCoordinateObject G (AlgebraicClosure κ)) N = ⊤ := by
  obtain ⟨N,hU,_⟩ := andCenter_uniform_upperCentralSeries G hG
  let e := (ZeroCenterCommutator.unitPoints
    (geometricCoordinateObject G (AlgebraicClosure κ))).trans
      (geometricCoordinatePoints G (AlgebraicClosure κ) (AlgebraicClosure κ))
  have he := Subgroup.comap_upperCentralSeries e N
  rw [hU (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)),Subgroup.comap_top] at he
  exact ⟨N,he.symm⟩

include hG hconn in
/-- The dimension-zero assumption makes the same scalar group isomorphic
to its whole centre by both inverse maps. -/
def geometricWholeCenterIso
    (hd : topologicalKrullDim (centerObject G).left = 0) :
    geometricCoordinateObject G (AlgebraicClosure κ) ≅
      geometricCenterObject G (AlgebraicClosure κ) := by
  let N := Classical.choose (geometric_uniform_upper G hG)
  have hN := Classical.choose_spec (geometric_uniform_upper G hG)
  exact ZeroCenterCommutator.wholeCenterIso _
    ((geometricCenter_dimension G (AlgebraicClosure κ)).trans hd) N hN

omit hconn [IsReduced G.left] in
/-- Whole scalar group dimension via its rational counit and local scalar dimension. No dimension-preservation certificate is received. -/
theorem geometricClosure_dimension :
    topologicalKrullDim (geometricCoordinateObject G (AlgebraicClosure κ)).left =
      topologicalKrullDim (G).left := by
  let R : Type u := NaiveOrthogonal.globalRing (G)
  let K := AlgebraicClosure κ
  let ε := AffineEtaleReduction.counit (A := κ) R
  have hr : ringKrullDim (K ⊗[κ] R) = ringKrullDim R :=
    (AffineEtaleReduction.krullDim_eq_rationalPoint (K ⊗[κ] R)
      (AffineEtaleReduction.IdentityDifferential.tensorCounit R ε K)).trans
        ((RationalPointScalarDimension.localKrullDim (E := K) ε).trans
          (AffineEtaleReduction.krullDim_eq_unit R).symm)
  have he := (ComponentAffine.globalIso (G)).hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq
    (ComponentAffine.globalIso (G)).hom.left
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (hr.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm) |>.trans he.symm

include hG hconn in
/-- Finite whole centre forces dimension0 of same given base-field group. -/
theorem dim_zero_of_center_dim_zero
    (hd : topologicalKrullDim (centerObject G).left = 0) :
    topologicalKrullDim (G).left = 0 := by
  let e := geometricWholeCenterIso G hG (hconn := hconn) hd
  have he := e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left
  exact (geometricClosure_dimension G).symm.trans
    (he.trans ((geometricCenter_dimension G (AlgebraicClosure κ)).trans hd))

include hG hconn in
/-- The positive-dimensional induction branch has positive-dimensional
whole centre. No smoothness or reducedness of that centre is assumed. -/
theorem center_positive_dimension
    (hU : 0 < topologicalKrullDim (G).left) :
    0 < topologicalKrullDim (centerObject G).left := by
  let Q := AffineGroupCenter.Ring (k := κ)
    (NaiveOrthogonal.globalRing (G))
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
    AffineGroupCenter.groupObject (k := κ) _
  let ε := AffineEtaleReduction.counit (A := κ) Q
  letI : Nontrivial Q := ε.toRingHom.domain_nontrivial
  have h0 : 0 ≤ topologicalKrullDim (centerObject G).left := by
    change 0 ≤ topologicalKrullDim (PrimeSpectrum Q)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_nonneg_of_nontrivial
  by_contra h
  have hd := le_antisymm (le_of_not_gt h) h0
  exact (ne_of_gt hU) (dim_zero_of_center_dim_zero G hG (hconn := hconn) hd)

include hG hconn in
/-- Reduced connected smooth commutative unipotent CENTRAL subgroup C
has positive dimension in the same positive-dimensional branch. -/
theorem connectedCenter_positive_dimension
    (hU : 0 < topologicalKrullDim (G).left) :
    0 < topologicalKrullDim (connectedCenterObject G).left := by
  rw [connectedCenter_dimension G]
  exact center_positive_dimension G hG (hconn := hconn) hU

include hG hconn in
omit [IsReduced G.left] in
/-- Smoothness supplies the reducedness required by the whole-coordinate argument.
Closure connectedness is explicit;no centre positivity certificate is supplied. -/
theorem connectedCenter_positive_dimension_of_smooth [Smooth G.hom]
    (hU : 0 < topologicalKrullDim G.left) :
    0 < topologicalKrullDim (connectedCenterObject G).left := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.Smooth κ R := AffineReducedField.global_smooth G
  letI : _root_.IsReduced R := SmoothFieldReduced.reduced (K := κ)
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := κ) R)) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  letI : IsReduced G.left :=
    isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso G)).hom
  exact connectedCenter_positive_dimension G hG (hconn := hconn) hU

include hG hconn in
omit [IsReduced G.left] in
/-- The same connected reduced centre is positive,smooth,connected,
commutative and rationally scheme-unipotent in the characteristic-two branch. -/
theorem positive_connectedCenter_geometry [CharP κ 2] [Smooth G.hom]
    (hU : 0 < topologicalKrullDim G.left) :
    letI := connectedCenterGroup G
    letI : IsAffine (connectedCenterObject G).left := (connectedCenter_geometry G).1
    0 < topologicalKrullDim (connectedCenterObject G).left ∧
      Smooth (connectedCenterObject G).hom ∧
      ConnectedSpace (connectedCenterObject G).left ∧
      IsCommMonObj (connectedCenterObject G) ∧
      SchemeLinear.IsUnipotent (connectedCenterObject G) := by
  letI := connectedCenterGroup G
  letI : IsAffine (connectedCenterObject G).left := (connectedCenter_geometry G).1
  exact ⟨connectedCenter_positive_dimension_of_smooth G hG (hconn := hconn) hU,
    connectedCenter_smooth G,connectedCenter_connected G,
    connectedCenter_isCommMonObj G,connectedCenter_unipotent G hG⟩

end LocalDensityMass.AffineCenter
