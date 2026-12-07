import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreIdeal
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor

/-! # The centre ring carries the TauCeti centre Hopf structure

Generic part (Mathlib only, arbitrary commutative ring `k`), for explicit algebra maps
`δ` (comultiplications) and `ε` (counits):
* `comul_comp_eq_of_surjective`, `counit_comp_eq_of_surjective`: if a surjection `p` intertwines
 the structure maps and `q = e ∘ p` does too, then `e` intertwines them.
* `groupLike_transport`, `basis_groupLike_transport`: group-like elements and a group-like basis
 move along an intertwining algebra map / algebra isomorphism.

Part, for the coordinate ring `R` of an affine group over a field `k`:
* `centreQuotientAlgEquiv R`: the TauCeti centre quotient `centerCoordinateHopfAlgebra
  (nativeHopfAlgCat R)` is isomorphic to the centre ring `AffineGroupCenter.Ring R`
 (comparison of centre ideals identifies the two whole ideals); it sends the TauCeti quotient map to
 `AffineGroupCenter.quotient R`.
* `centreQuotient_comultiplication`, `centreQuotient_counit`: under this isomorphism the comultiplication and counit of the centre group `AffineGroupCenter.groupObject R` are the
 TauCeti (Mathlib quotient) bialgebra comultiplication and counit.

The side uses `AffineGroupCenter.inclusion_isMonHom` with
`AffineGroupMorphismCoordinates.comultiplication`/`counit`; the TauCeti side uses the definitional
quotient formulas (`Bialgebra.Quotient.comul_mk`, `counit_mk`) and `AffineHopf.comulAlgHom_eq_comultiplication`,
`counitAlgHom_eq_counit`. The whole centre is kept. No reducedness is assumed.
-/

open CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section Generic

variable {k R Q T : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing Q] [Algebra k Q]
  [CommRing T] [Algebra k T]

/-- A surjection intertwining comultiplications forces the factor map to intertwine them. -/
theorem comul_comp_eq_of_surjective (δR : R →ₐ[k] R ⊗[k] R) (δQ : Q →ₐ[k] Q ⊗[k] Q)
    (δT : T →ₐ[k] T ⊗[k] T) (p : R →ₐ[k] Q) (hp : Function.Surjective p) (e : Q →ₐ[k] T)
    (q : R →ₐ[k] T) (hq : e.comp p = q)
    (hQ : δQ.comp p = (Algebra.TensorProduct.map p p).comp δR)
    (hT : δT.comp q = (Algebra.TensorProduct.map q q).comp δR) :
    δT.comp e = (Algebra.TensorProduct.map e e).comp δQ := by
  subst hq
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  have h1 := AlgHom.congr_fun hT x
  have h2 := AlgHom.congr_fun hQ x
  simp only [AlgHom.comp_apply] at h1 h2 ⊢
  rw [h1, h2, ← AlgHom.comp_apply (Algebra.TensorProduct.map e e),
    ← Algebra.TensorProduct.map_comp]

/-- A surjection intertwining counits forces the factor map to intertwine them. -/
theorem counit_comp_eq_of_surjective (εR : R →ₐ[k] k) (εQ : Q →ₐ[k] k) (εT : T →ₐ[k] k)
    (p : R →ₐ[k] Q) (hp : Function.Surjective p) (e : Q →ₐ[k] T)
    (q : R →ₐ[k] T) (hq : e.comp p = q)
    (hQ : εQ.comp p = εR) (hT : εT.comp q = εR) :
    εT.comp e = εQ := by
  subst hq
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  have h1 := AlgHom.congr_fun hT x
  have h2 := AlgHom.congr_fun hQ x
  simp only [AlgHom.comp_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- An intertwining algebra map sends group-like elements to group-like elements. -/
theorem groupLike_transport (δQ : Q →ₐ[k] Q ⊗[k] Q) (δT : T →ₐ[k] T ⊗[k] T)
    (εQ : Q →ₐ[k] k) (εT : T →ₐ[k] k) (e : Q →ₐ[k] T)
    (hδ : δT.comp e = (Algebra.TensorProduct.map e e).comp δQ) (hε : εT.comp e = εQ)
    {g : Q} (hg : δQ g = g ⊗ₜ[k] g) (hg1 : εQ g = 1) :
    δT (e g) = e g ⊗ₜ[k] e g ∧ εT (e g) = 1 := by
  constructor
  · have h := AlgHom.congr_fun hδ g
    simp only [AlgHom.comp_apply] at h
    rw [h, hg, Algebra.TensorProduct.map_tmul]
  · have h := AlgHom.congr_fun hε g
    simp only [AlgHom.comp_apply] at h
    rw [h, hg1]

/-- A basis of group-like elements moves along an intertwining algebra isomorphism. -/
theorem basis_groupLike_transport {Idx : Type u} (δQ : Q →ₐ[k] Q ⊗[k] Q)
    (δT : T →ₐ[k] T ⊗[k] T) (εQ : Q →ₐ[k] k) (εT : T →ₐ[k] k) (e : Q ≃ₐ[k] T)
    (hδ : δT.comp e.toAlgHom = (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp δQ)
    (hε : εT.comp e.toAlgHom = εQ) (b : Module.Basis Idx k Q)
    (hb : ∀ i, δQ (b i) = b i ⊗ₜ[k] b i ∧ εQ (b i) = 1) :
    ∃ c : Module.Basis Idx k T, ∀ i, δT (c i) = c i ⊗ₜ[k] c i ∧ εT (c i) = 1 := by
  refine ⟨b.map e.toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply]
  exact groupLike_transport δQ δT εQ εT e.toAlgHom hδ hε (hb i).1 (hb i).2

end Generic

section CoordinateAlgebra

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) R)]

attribute [local instance] LocalDensityMass.AffineGroupCenter.groupObject

/-- The TauCeti centre ideal of the Hopf algebra, typed as an ideal of `R`. -/
noncomputable def nativeCentreIdeal : Ideal R :=
  (TauCeti.CommHopfAlgCat.centerDefiningIdeal (nativeHopfAlgCat (k := k) R)).toIdeal

/-- Comparison of centre ideals, restated with both sides typed as ideals of `R`. -/
theorem nativeCentreIdeal_eq :
    nativeCentreIdeal (k := k) R = LocalDensityMass.AffineGroupCenter.ideal (k := k) R :=
  centerDefiningIdeal_nativeHopfAlgCat (k := k) R

-- Instance search does not find these; same pattern as `UnitriangularDepthScheme.lean:20`.
local instance centreIdealTwoSided :
    (LocalDensityMass.AffineGroupCenter.ideal (k := k) R).IsTwoSided :=
  Ideal.instIsTwoSided _
local instance nativeCentreIdealTwoSided : (nativeCentreIdeal (k := k) R).IsTwoSided :=
  Ideal.instIsTwoSided _

/-- The same isomorphism, elaborated on quotients of `R` only. -/
noncomputable def centreQuotientAlgEquivR :
    (R ⧸ nativeCentreIdeal (k := k) R) ≃ₐ[k]
      R ⧸ LocalDensityMass.AffineGroupCenter.ideal (k := k) R :=
  Ideal.quotientEquivAlgOfEq (A := R) k (nativeCentreIdeal_eq (k := k) R)

/-- The TauCeti centre quotient of the Hopf algebra is the centre ring (comparison of centre ideals
identifies the two whole ideals). -/
noncomputable def centreQuotientAlgEquiv :
    TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra (nativeHopfAlgCat (k := k) R) ≃ₐ[k]
      LocalDensityMass.AffineGroupCenter.Ring (k := k) R :=
  centreQuotientAlgEquivR (k := k) R

/-- The TauCeti centre quotient map of the Hopf algebra. -/
noncomputable def nativeCentreMk :
    R →ₐ[k] TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra (nativeHopfAlgCat (k := k) R) :=
  Ideal.Quotient.mkₐ k (nativeCentreIdeal (k := k) R)

theorem nativeCentreMk_surjective : Function.Surjective (nativeCentreMk (k := k) R) :=
  Ideal.Quotient.mkₐ_surjective k _

/-- The isomorphism carries the TauCeti quotient map to the centre quotient map. -/
theorem centreQuotientAlgEquiv_comp_mk :
    (centreQuotientAlgEquiv (k := k) R).toAlgHom.comp (nativeCentreMk (k := k) R) =
      LocalDensityMass.AffineGroupCenter.quotient (k := k) R :=
  AlgHom.ext fun _ => rfl

/-- The comultiplication of the centre group is the
TauCeti centre-quotient comultiplication. -/
theorem centreQuotient_comultiplication :
    (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k)
        (LocalDensityMass.AffineGroupCenter.Ring (k := k) R)).comp
        (centreQuotientAlgEquiv (k := k) R).toAlgHom =
      (Algebra.TensorProduct.map (centreQuotientAlgEquiv (k := k) R).toAlgHom
          (centreQuotientAlgEquiv (k := k) R).toAlgHom).comp
        (_root_.Bialgebra.comulAlgHom k
          (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra (nativeHopfAlgCat (k := k) R))) := by
  haveI : IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap
      (LocalDensityMass.AffineGroupCenter.quotient (k := k) R)) :=
    LocalDensityMass.AffineGroupCenter.inclusion_isMonHom (k := k) R
  refine comul_comp_eq_of_surjective
    (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) R) _ _
    (nativeCentreMk (k := k) R) (nativeCentreMk_surjective (k := k) R) _ _
    (centreQuotientAlgEquiv_comp_mk (k := k) R) ?_
    (LocalDensityMass.AffineGroupMorphismCoordinates.comultiplication
      (LocalDensityMass.AffineGroupCenter.quotient (k := k) R))
  exact AlgHom.ext fun _ => rfl

/-- The counit of the centre group is the TauCeti
centre-quotient counit. -/
theorem centreQuotient_counit :
    (LocalDensityMass.AffineEtaleReduction.counit (A := k)
        (LocalDensityMass.AffineGroupCenter.Ring (k := k) R)).comp
        (centreQuotientAlgEquiv (k := k) R).toAlgHom =
      _root_.Bialgebra.counitAlgHom k
        (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra (nativeHopfAlgCat (k := k) R)) := by
  haveI : IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap
      (LocalDensityMass.AffineGroupCenter.quotient (k := k) R)) :=
    LocalDensityMass.AffineGroupCenter.inclusion_isMonHom (k := k) R
  refine counit_comp_eq_of_surjective
    (LocalDensityMass.AffineEtaleReduction.counit (A := k) R) _ _
    (nativeCentreMk (k := k) R) (nativeCentreMk_surjective (k := k) R) _ _
    (centreQuotientAlgEquiv_comp_mk (k := k) R) ?_
    (LocalDensityMass.AffineGroupMorphismCoordinates.counit
      (LocalDensityMass.AffineGroupCenter.quotient (k := k) R))
  exact AlgHom.ext fun _ => rfl

end CoordinateAlgebra

end LocalDensityMass.Foundations.ReductiveGroups
