import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagGroup
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphChart
import LocalDensityMass.Foundations.FlatDescent.GraphChartMorphismDescent
import LocalDensityMass.Foundations.Representations.FiniteCoordinateRepresentation
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisGroupCore

/-! Whole Gamma preservation and closed-subscheme lifts for graph stabilizers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
universe u v
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory targetGroup
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- The affine point with same global coordinates gives both old arrays on every Scheme. -/
theorem global_matrixPoints_gamma (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    matrixPoints G b r (NaiveOrthogonal.globalRing X)
      (affineMap (NaiveOrthogonal.globalPullback p) ≫ (ComponentAffine.globalIso G).inv) =
      RepresentationOrbit.arrays G b r X p := by
  let R := coordinateRing G
  let S := NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) k)
  let f : affine (A := k) R ⟶ affine (A := k) S :=
    (ComponentAffine.globalIso G).inv ≫ r.morphism
  let φ := coordinates S f
  let ψ := NaiveOrthogonal.globalPullback p
  have hf : affineMap φ = f := affineMap_coordinates _ _
  have hr : (r.morphism : G ⟶ affine (A := k) S) =
      (ComponentAffine.globalIso G).hom ≫ affineMap φ := by
    calc
      _ = (ComponentAffine.globalIso G).hom ≫ f := by
        change _ = (ComponentAffine.globalIso G).hom ≫
          ((ComponentAffine.globalIso G).inv ≫ (r.morphism : G ⟶ affine (A := k) S))
        rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
      _ = _ := congrArg (fun q : affine (A := k) R ⟶ affine (A := k) S =>
        (ComponentAffine.globalIso G).hom ≫ q) hf.symm
  have hc : (affineMap ψ ≫ (ComponentAffine.globalIso G).inv) ≫ r.morphism =
      NaiveOrthogonal.affinePoint 0 (ψ.comp φ) := by
    calc
      _ = affineMap ψ ≫ f := Category.assoc _ _ _
      _ = affineMap ψ ≫ affineMap φ := congrArg
        (fun q : affine (A := k) R ⟶ affine (A := k) S => affineMap ψ ≫ q) hf.symm
      _ = _ := (affineMap_comp φ ψ).symm
  have he : NaiveOrthogonal.overHomEquiv 0 X (p ≫ r.morphism) = ψ.comp φ := by
    change NaiveOrthogonal.affineOverHomEquiv S X (p ≫ r.morphism) = _
    calc
      _ = NaiveOrthogonal.affineOverHomEquiv S X
          ((p ≫ (ComponentAffine.globalIso G).hom) ≫ affineMap φ) :=
        congrArg (NaiveOrthogonal.affineOverHomEquiv S X)
          ((congrArg (fun q : G ⟶ affine (A := k) S => p ≫ q) hr).trans
            (Category.assoc _ _ _).symm)
      _ = _ := (ComponentAffine.coordinates_spec_comp _ _ X _ φ).trans
        (congrArg (fun q => q.comp φ) (RepresentationProjectiveCharts.globalIso_coordinates G p))
  calc
    _ = NaiveOrthogonal.affinePointsMulEquiv 0 _ (NaiveOrthogonal.affinePoint 0 (ψ.comp φ)) :=
      congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 _) hc
    _ = NaiveOrthogonal.represented 0 (ψ.comp φ) :=
      NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 _
    _ = _ := congrArg (NaiveOrthogonal.represented 0) he.symm

/-- Entire Gamma(X)-scalar flag preservation gives a UNIQUE whole lift,
including nonaffine and nonreduced tests, with the same closed coefficient ideal. -/
theorem flagGamma_lift_iff (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃! q : X ⟶ flagClosedObject G b r s, q ≫ flagClosedInclusion G b r s = p) ↔
      ∀ W ∈ s, ∀ (d : Bool) (z : NaiveOrthogonal.globalRing X ⊗[k] V),
        z ∈ LinearMap.range (AlgebraTensorModule.lTensor
          (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) →
        Matrix.toLin (b.baseChange (NaiveOrthogonal.globalRing X))
          (b.baseChange (NaiveOrthogonal.globalRing X))
          (if d then (RepresentationOrbit.arrays G b r X p).inverse
            else (RepresentationOrbit.arrays G b r X p).matrix) z ∈
          LinearMap.range (AlgebraTensorModule.lTensor
            (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) := by
  letI := flagClosedInclusion_mono G b r s
  constructor
  · rintro ⟨q,rfl,_⟩ W hW d z hz
    exact flagClosed_point_preserves b G r s X q W hW d z hz
  · intro hp
    let q := affineMap (NaiveOrthogonal.globalPullback p) ≫ (ComponentAffine.globalIso G).inv
    have hq : q ∈ flagScalarSubgroup G b r s (NaiveOrthogonal.globalRing X) := by
      intro W hW d z hz
      have h := hp W hW d z hz
      cases d
      · change operators G b r _ q z ∈ _
        rw [operators_toLin,global_matrixPoints_gamma]
        exact h
      · change operators G b r _ q⁻¹ z ∈ _
        rw [operators_toLin,map_inv]
        change Matrix.toLin _ _ (matrixPoints G b r _ q).inverse z ∈ _
        rw [global_matrixPoints_gamma]
        exact h
    have hk := (flagIdeal_le_ker_iff_subspaces G b r s _ q).mpr hq
    have hc : coordinates (coordinateRing G) (q ≫ (ComponentAffine.globalIso G).hom) =
        NaiveOrthogonal.globalPullback p := by
      simp only [q,Category.assoc,Iso.inv_hom_id,Category.comp_id,coordinates_affineMap]
    rw [hc] at hk
    obtain ⟨t,ht⟩ := (flagClosed_lift_iff G b r s X p).mpr hk
    refine ⟨t,ht,?_⟩
    intro z hz
    exact (cancel_mono (flagClosedInclusion G b r s)).mp (hz.trans ht.symm)
end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.SubspaceGraphChart
variable {k : Type u} [Field k] {I J : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The same zero-graph section is natural on every Scheme. -/
theorem point_zero_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X) :
    f ≫ point (I := I) (J := J) X 0 = point Y 0 := by
  apply hom_ext
  rw [coordinates_precompose,point_coordinates,point_coordinates]
  ext i j
  exact map_zero (NaiveOrthogonal.globalPullback f)

/-- Two inverse linear operators preserving a whole submodule give equality of its entire image. -/
theorem map_eq_of_inverse_preserves {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (U : Submodule R M) (f g : Module.End R M) (hfg : f.comp g = LinearMap.id)
    (hf : ∀ z ∈ U, f z ∈ U) (hg : ∀ z ∈ U, g z ∈ U) : U.map f = U := by
  apply le_antisymm
  · rintro z ⟨w,hw,rfl⟩
    exact hf w hw
  · intro z hz
    refine ⟨g z,hg z hz,?_⟩
    exact congrArg (fun a : Module.End R M => a z) hfg
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.GraphChartMorphismDescent
/-- Two open covers give unique whole lifts through the same Mono.
All tests and regular parameter triangles are retained in the local hypothesis. -/
theorem factor_of_two_covers {B : Scheme.{u}} {I J : Type v} {P E S X : Over B}
    (U : I → Over B) (j : ∀ i, U i ⟶ P) [∀ i, IsOpenImmersion (j i).left]
    (cover : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)
    (V : J → Over B) (k : ∀ t, V t ⟶ P) [∀ t, IsOpenImmersion (k t).left]
    (cover' : ∀ x : P.left, ∃ t, ∃ y : (V t).left, (k t).left y = x)
    (inc : S ⟶ E) [Mono inc] (a : P ⟶ E) (x : X ⟶ P)
    (hl : ∀ (T : Over B) (i : I) (t : J) (p : T ⟶ U i) (q : T ⟶ V t) (f : T ⟶ X),
      p ≫ j i = f ≫ x → q ≫ k t = f ≫ x →
        ∃ s : T ⟶ S, s ≫ inc = f ≫ x ≫ a) :
    ∃! s : X ⟶ S, s ≫ inc = x ≫ a := by
  apply OrbitAtlasRelation.factorOver_of_cover inc (x ≫ a) (testCover U j cover X x)
  intro i
  let Y := testPiece U j cover X x i
  let e := testInclusion U j cover X x i
  let p := testToOpen U j cover X x i
  have hp : p ≫ j i = e ≫ x := testToOpen_fac U j cover X x i
  apply ExistsUnique.exists
  apply OrbitAtlasRelation.factorOver_of_cover inc (e ≫ x ≫ a) (testCover V k cover' Y (e ≫ x))
  intro t
  let T := testPiece V k cover' Y (e ≫ x) t
  let f := testInclusion V k cover' Y (e ≫ x) t
  let q := testToOpen V k cover' Y (e ≫ x) t
  have hq : q ≫ k t = f ≫ e ≫ x := testToOpen_fac V k cover' Y (e ≫ x) t
  have hp' : (f ≫ p) ≫ j i = (f ≫ e) ≫ x := by simp only [Category.assoc,hp]
  obtain ⟨s,hs⟩ := hl T i t (f ≫ p) q (f ≫ e) hp' (by simpa only [Category.assoc] using hq)
  refine ⟨s,?_⟩
  change s ≫ inc = f ≫ e ≫ x ≫ a
  simpa only [Category.assoc] using hs
end LocalDensityMass.GraphChartMorphismDescent
