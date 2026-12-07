import LocalDensityMass.Geometry.Components.OddComponents.TwistedOrbitImagesCore
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusDescent
import LocalDensityMass.Foundations.FlatDescent.RationalScalarHomDescentCore
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosurePointLifts
import LocalDensityMass.Foundations.FlatDescent.RationalScalarInjectionCore

/-! Finite-field Lang correction for affine group maps. Frobenius,
whole coordinates, kernel lifts and the quotient triangle are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFieldLangLift
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]

/-- True scalar Lang surjectivity gives Lang surjectivity on the same
 closure-field test, with both field-test projections. -/
theorem lang_field_surjective [GrpObj (AffineEtaleReduction.affine (A := k) R)]
    [Algebra.Smooth k R]
    [ConnectedSpace (PrimeSpectrum (R ⊗[k] AlgebraicClosure k))] :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
      AffineEtaleReduction.affine (A := k) R => p ≫ FiniteFieldScheme.lang k R) := by
  let K := AlgebraicClosure k
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := K) (R ⊗[k] K)) := GroupFiberNeighborhood.tensorGroup (A := k) R K
  intro p
  let e := KernelPoint.fieldTests (k := k) K R
  let t := e.symm p
  let i := ComponentAffine.sameFieldTestIso (k := K)
  obtain ⟨g,hg⟩ := ScalarLang.lang_affinePoints_surjective k R K (i.hom ≫ t)
  change g ≫ ScalarLang.lang k R K = i.hom ≫ t at hg
  let q := i.inv ≫ g
  have hq : q ≫ ScalarLang.lang k R K = t := by
    rw [show q = i.inv ≫ g from rfl,Category.assoc,hg,Iso.inv_hom_id_assoc]
  refine ⟨e q,?_⟩
  change e q ≫ FiniteFieldScheme.lang k R = p
  rw [← ScalarLang.lang_fieldTests,hq,e.apply_symm_apply]

/-- Affine morphisms commute with finite-field Frobenius. -/
theorem frobenius_natural {S : Type u} [CommRing S] [Algebra k S]
    (f : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) S) :
    FiniteFieldScheme.frobenius k R ≫ f = f ≫ FiniteFieldScheme.frobenius k S := by
  rw [← AffineEtaleReduction.affineMap_coordinates S f]
  change AffineEtaleReduction.affineMap _ ≫ AffineEtaleReduction.affineMap _ =
    AffineEtaleReduction.affineMap _ ≫ AffineEtaleReduction.affineMap _
  rw [← AffineEtaleReduction.affineMap_comp,← AffineEtaleReduction.affineMap_comp,
    FiniteFieldScheme.coordinateFrobenius_natural]

/-- A whole Frobenius-fixed closure point descends to a rational point
 by the finite-field fixed-scalar theorem, with the entire scalar triangle. -/
theorem rational_of_frobenius_fixed
    (p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ AffineEtaleReduction.affine (A := k) R)
    (hp : p ≫ FiniteFieldScheme.frobenius k R = p) :
    ∃ r : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) R,
      AffineEtaleReduction.affineMap (Algebra.ofId k (AlgebraicClosure k)) ≫ r = p := by
  let φ := AffineEtaleReduction.coordinates R p
  have hv (b : R) : ∃ a : k, algebraMap k (AlgebraicClosure k) a = φ b := by
    apply FrobeniusDescent.pow_card_fixed k
    have h := congrArg (fun z => AffineEtaleReduction.coordinates R z b) hp
    rw [FiniteFieldScheme.frobenius_coordinates] at h
    exact h
  have hφ (b : R) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : σ (φ b) = φ b := by
    obtain ⟨a,ha⟩ := hv b
    rw [← ha,σ.commutes]
  let ψ := RationalPointScalar.descendHom φ hφ
  refine ⟨AffineEtaleReduction.affineMap ψ,?_⟩
  rw [← AffineEtaleReduction.affineMap_comp]
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  change AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap _) = φ
  rw [AffineEtaleReduction.coordinates_affineMap]
  ext b
  exact RationalPointScalar.descendHom_coordinates φ hφ b

variable {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [GrpObj (AffineEtaleReduction.affine (A := k) S)] [GrpObj (AffineEtaleReduction.affine (A := k) T)]

/-- Lang correction supplies rational lifts through the group
 map. Kernel lifting is only needed on the closure-field test. -/
theorem rational_surjective
    [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    (f : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) S)
    (i : AffineEtaleReduction.affine (A := k) T ⟶ AffineEtaleReduction.affine (A := k) R)
    [IsMonHom f] [IsMonHom i] [Surjective f.left]
    (hi : i ≫ f = 1)
    (hk : ∀ p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ AffineEtaleReduction.affine (A := k) R,
      p ≫ f = 1 → ∃ n : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
        AffineEtaleReduction.affine (A := k) T, n ≫ i = p)
    (hL : Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
      AffineEtaleReduction.affine (A := k) T => p ≫ FiniteFieldScheme.lang k T)) :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) k ⟶
      AffineEtaleReduction.affine (A := k) R => p ≫ f) := by
  letI : IsMonHom (FiniteFieldScheme.frobenius k R) := FiniteFieldScheme.frobenius_isMonHom k R
  let K := AlgebraicClosure k
  let c := AffineEtaleReduction.affineMap (Algebra.ofId k K)
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) R).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) S).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : IsAffine (AffineEtaleReduction.affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (AffineEtaleReduction.affine (A := k) S).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  intro p
  obtain ⟨g,hg⟩ := AffineGeometricFinite.closure_points_surjective f (c ≫ p)
  change g ≫ f = c ≫ p at hg
  have hp : p ≫ FiniteFieldScheme.frobenius k S = p := by
    apply (AffineEtaleReduction.coordinatesEquiv S).injective
    change AffineEtaleReduction.coordinates S (p ≫ _) = AffineEtaleReduction.coordinates S p
    ext b
    rw [FiniteFieldScheme.frobenius_coordinates,FiniteField.pow_card]
  let Fg := g ≫ FiniteFieldScheme.frobenius k R
  have hFg : Fg ≫ f = c ≫ p := by
    dsimp only [Fg]
    rw [Category.assoc,frobenius_natural,← Category.assoc,hg,Category.assoc,hp]
  obtain ⟨n,hn⟩ := hk (g * Fg⁻¹) (by
    rw [MonObj.mul_comp,GrpObj.inv_comp,hg,hFg,mul_inv_cancel])
  obtain ⟨a,ha⟩ := hL n
  change a ≫ FiniteFieldScheme.lang k T = n at ha
  have hd : (a ≫ i)⁻¹ * ((a ≫ i) ≫ FiniteFieldScheme.frobenius k R) = g * Fg⁻¹ := by
    have h := congrArg (fun z => z ≫ i) ha
    rw [FiniteFieldScheme.lang_points,MonObj.mul_comp,GrpObj.inv_comp,
      Category.assoc,frobenius_natural,← Category.assoc,hn] at h
    exact h
  let z := (a ≫ i) * g
  have hz : z ≫ FiniteFieldScheme.frobenius k R = z := by
    change ((a ≫ i) * g) ≫ _ = (a ≫ i) * g
    rw [MonObj.mul_comp,(inv_mul_eq_iff_eq_mul).mp hd]
    change ((a ≫ i) * (g * Fg⁻¹)) * Fg = (a ≫ i) * g
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨r,hr⟩ := rational_of_frobenius_fixed R z hz
  refine ⟨r,ReducedTestDiagonal.rational_scalar_injective K _ ?_⟩
  change c ≫ (r ≫ f) = c ≫ p
  rw [← Category.assoc,hr]
  change ((a ≫ i) * g) ≫ f = _
  rw [MonObj.mul_comp,Category.assoc,hi,MonObj.comp_one,one_mul,hg]

/-- The same correction lemma on arbitrary affine source/target schemes,
 retaining the affine kernel and every triangle. -/
theorem rational_surjective_over
    {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
    [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (f : G ⟶ H) (i : AffineEtaleReduction.affine (A := k) T ⟶ G)
    [IsMonHom f] [IsMonHom i] [Surjective f.left]
    (hi : i ≫ f = 1)
    (hk : ∀ p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ G,
      p ≫ f = 1 → ∃ n : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
        AffineEtaleReduction.affine (A := k) T, n ≫ i = p)
    (hL : Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
      AffineEtaleReduction.affine (A := k) T => p ≫ FiniteFieldScheme.lang k T)) :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) k ⟶ G => p ≫ f) := by
  let e := ComponentAffine.globalIso G
  let t := ComponentAffine.globalIso H
  letI := AffineFieldFlat.coordinateGroup G
  letI := AffineFieldFlat.coordinateGroup H
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom t.hom := CategoryTheory.isMonHom_ofIso _
  letI := ComponentAffine.globalFiniteType G
  letI := ComponentAffine.globalFiniteType H
  let j := i ≫ e.hom
  let f' := e.inv ≫ f ≫ t.hom
  letI : IsMonHom j := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom f' := CategoryTheory.instIsMonHomComp _ _
  letI : Surjective f'.left := by change Surjective (_ ≫ _ ≫ _); infer_instance
  have hj : j ≫ f' = 1 := by
    simp only [j,f',Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc i f,hi,MonObj.one_comp]
  have hk' : ∀ p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶
      AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G),
      p ≫ f' = 1 → ∃ n, n ≫ j = p := by
    intro p hp
    have hh : (p ≫ e.inv) ≫ f = 1 := by
      apply (cancel_mono t.hom).mp
      simpa only [f',Category.assoc,MonObj.one_comp] using hp
    obtain ⟨n,hn⟩ := hk (p ≫ e.inv) hh
    refine ⟨n,?_⟩
    dsimp only [j]
    rw [← Category.assoc,hn,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  intro p
  obtain ⟨r,hr⟩ := rational_surjective (NaiveOrthogonal.globalRing G) f' j hj hk' hL (p ≫ t.hom)
  refine ⟨r ≫ e.inv,?_⟩
  apply (cancel_mono t.hom).mp
  exact hr

end LocalDensityMass.FiniteFieldLangLift
