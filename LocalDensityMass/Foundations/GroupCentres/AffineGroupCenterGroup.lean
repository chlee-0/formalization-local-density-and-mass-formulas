import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGlobalPointsBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineSchemeTestExt
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Categorical group and whole all-scheme centrality of the same centre quotient. No group/Hopf/coaction certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineGroupCenter
universe u
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

/-- Every scalar map preserves universal centrality,including the
entire tower of further scalar maps. -/
def pointMap {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    (a : T →ₐ[k] S) : pointSubgroup (k := k) (R := R) T →* pointSubgroup (k := k) (R := R) S where
  toFun p := ⟨pointsMap R a p.val,by
    intro U _ _ b q
    have h := p.property U (b.comp a) q
    have he : pointsMap R b (pointsMap R a p.val) = pointsMap R (b.comp a) p.val := by
      change affineMap b ≫ (affineMap a ≫ p.val) = affineMap (b.comp a) ≫ p.val
      rw [affineMap_comp,Category.assoc]
    rw [he]
    exact h⟩
  map_one' := Subtype.ext ((pointsMap R a).map_one)
  map_mul' p q := Subtype.ext ((pointsMap R a).map_mul p.val q.val)

/-- Both quotient coordinates commute with every scalar map. -/
theorem represented_natural {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    (a : T →ₐ[k] S) (f : Ring (k := k) R →ₐ[k] T) :
    represented (a.comp f) = pointMap R a (represented f) := by
  apply Subtype.ext
  change affineMap ((a.comp f).comp (quotient (k := k) R)) =
    affineMap a ≫ affineMap (f.comp (quotient (k := k) R))
  rw [AlgHom.comp_assoc,affineMap_comp]

/-- Universal central groups on Gamma of every scheme test. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (pointSubgroup (k := k) (R := R) (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (pointMap R (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply Subtype.ext
    change affineMap (NaiveOrthogonal.globalPullback (𝟙 X.unop)) ≫ p.val = p.val
    have hc : NaiveOrthogonal.globalPullback (𝟙 X.unop) =
        AlgHom.id k (NaiveOrthogonal.globalRing X.unop) := by
      apply AlgHom.ext
      intro r
      simp [NaiveOrthogonal.globalPullback] <;> rfl
    rw [hc]
    have hi : affineMap (AlgHom.id k (NaiveOrthogonal.globalRing X.unop)) =
        𝟙 (affine (A := k) (NaiveOrthogonal.globalRing X.unop)) := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [hi,Category.id_comp]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply Subtype.ext
    change affineMap (NaiveOrthogonal.globalPullback ((f ≫ g).unop)) ≫ p.val =
      affineMap (NaiveOrthogonal.globalPullback g.unop) ≫
        (affineMap (NaiveOrthogonal.globalPullback f.unop) ≫ p.val)
    have hc : NaiveOrthogonal.globalPullback ((f ≫ g).unop) =
        (NaiveOrthogonal.globalPullback g.unop).comp (NaiveOrthogonal.globalPullback f.unop) := by
      apply AlgHom.ext
      intro r
      simp [NaiveOrthogonal.globalPullback] <;> rfl
    rw [hc,affineMap_comp,Category.assoc]

/-- The same quotient represents these whole scheme-test groups. -/
def schemeRepresented : (pointPresheaf R ⋙ forget GrpCat).RepresentableBy (object (k := k) R) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) X).trans represented
  homEquiv_comp f g := by
    change represented (NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) _ (f ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,represented_natural]
    rfl

/-- GrpObj of the closed centre quotient,constructed by its
represented point groups on all schemes. -/
def groupObject : GrpObj (object (k := k) R) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf R) (schemeRepresented R)
local instance ownCentreGroup : GrpObj (object (k := k) R) := groupObject R

/-- The group on every scheme test is exactly the universal centre subgroup. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object (k := k) R) ≃* pointSubgroup (k := k) (R := R) (NaiveOrthogonal.globalRing X) where
  toEquiv := (schemeRepresented R).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf R)
    (schemeRepresented R)).hom.app (op X)).hom.map_mul

/-- The closed inclusion induces a group map on every test. -/
def inclusionPointHom (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object (k := k) R) →* (X ⟶ affine (A := k) R) :=
  (globalPointsMulEquiv R X).symm.toMonoidHom.comp
    ((pointSubgroup (k := k) (R := R) (NaiveOrthogonal.globalRing X)).subtype.comp
      (schemePointsMulEquiv R X).toMonoidHom)

/-- The group map is whole postcomposition with the quotient inclusion. -/
theorem inclusionPointHom_apply (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object (k := k) R) : inclusionPointHom R X p = p ≫ inclusion (k := k) R := by
  apply (globalPointsMulEquiv R X).injective
  change globalPointsMulEquiv R X ((globalPointsMulEquiv R X).symm
    ((schemePointsMulEquiv R X p).val)) = _
  rw [MulEquiv.apply_symm_apply]
  change affineMap ((NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) X p).comp
    (quotient (k := k) R)) = affineMap (NaiveOrthogonal.affineOverHomEquiv R X
      (p ≫ affineMap (quotient (k := k) R)))
  rw [ComponentAffine.coordinates_spec_comp]

/-- Both full categorical group diagrams for the same closed inclusion. -/
theorem inclusion_isMonHom : IsMonHom (inclusion (k := k) R) := by
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    simpa only [inclusionPointHom_apply] using (inclusionPointHom R (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (inclusionPointHom R (object (k := k) R ⊗ object (k := k) R)).map_mul (fst _ _) (snd _ _)
    simp only [inclusionPointHom_apply] at h
    change (fst (object (k := k) R) (object (k := k) R) * snd _ _) ≫ inclusion (k := k) R = _ at h
    change (fst (object (k := k) R) (object (k := k) R) * snd _ _) ≫ inclusion (k := k) R =
      (inclusion (k := k) R ⊗ₘ inclusion (k := k) R) ≫ μ
    rw [h]
    change (fst _ _ ≫ inclusion (k := k) R) * (snd _ _ ≫ inclusion (k := k) R) = _
    rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- Every centre point commutes with every group point
on every scheme,including nonaffine/nonreduced/nonflat tests. -/
theorem schemePoints_commute (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object (k := k) R) (q : X ⟶ affine (A := k) R) :
    Commute (p ≫ inclusion (k := k) R) q := by
  have h := (schemePointsMulEquiv R X p).property (NaiveOrthogonal.globalRing X)
    (AlgHom.id k _) (globalPointsMulEquiv R X q)
  have hi (x : affine (A := k) (NaiveOrthogonal.globalRing X) ⟶ affine (A := k) R) :
      pointsMap R (AlgHom.id k _) x = x := by
    change affineMap (AlgHom.id k _) ≫ x = x
    have he : affineMap (AlgHom.id k (NaiveOrthogonal.globalRing X)) =
        𝟙 (affine (A := k) (NaiveOrthogonal.globalRing X)) := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [he,Category.id_comp]
  rw [hi] at h
  have he : globalPointsMulEquiv R X (p ≫ inclusion (k := k) R) =
      (schemePointsMulEquiv R X p).val := by
    rw [← inclusionPointHom_apply]
    change globalPointsMulEquiv R X ((globalPointsMulEquiv R X).symm _) = _
    exact MulEquiv.apply_symm_apply _ _
  apply (globalPointsMulEquiv R X).injective
  change globalPointsMulEquiv R X ((p ≫ inclusion (k := k) R)*q) =
    globalPointsMulEquiv R X (q*(p ≫ inclusion (k := k) R))
  rw [map_mul,map_mul,he]
  exact h.eq

/-- Universal whole-scheme centrality retains every further test morphism. -/
theorem inclusion_universallyCentral (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object (k := k) R) (Y : Over (NaiveOrthogonal.Base (A := k)))
    (f : Y ⟶ X) (q : Y ⟶ affine (A := k) R) :
    Commute (f ≫ (p ≫ inclusion (k := k) R)) q := by
  simpa only [Category.assoc] using schemePoints_commute R Y (f ≫ p) q

/-- Whole Gamma equations give the unique quotient factor on all tests. -/
def schemeLift (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ideal (k := k) R ≤ RingHom.ker (NaiveOrthogonal.affineOverHomEquiv R X p)) :
    X ⟶ object (k := k) R :=
  (NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) X).symm
    (lift (NaiveOrthogonal.affineOverHomEquiv R X p) hp)

theorem schemeLift_comp (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ideal (k := k) R ≤ RingHom.ker (NaiveOrthogonal.affineOverHomEquiv R X p)) :
    schemeLift R X p hp ≫ inclusion (k := k) R = p := by
  apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
  change (NaiveOrthogonal.affineOverHomEquiv R X)
    (schemeLift R X p hp ≫ affineMap (quotient (k := k) R)) = _
  rw [ComponentAffine.coordinates_spec_comp]
  change ((NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) X)
    ((NaiveOrthogonal.affineOverHomEquiv (Ring (k := k) R) X).symm _)).comp _ = _
  rw [Equiv.apply_symm_apply,lift_comp]

theorem schemeLift_unique (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ideal (k := k) R ≤ RingHom.ker (NaiveOrthogonal.affineOverHomEquiv R X p))
    (q : X ⟶ object (k := k) R) (hq : q ≫ inclusion (k := k) R = p) : q = schemeLift R X p hp := by
  letI := inclusion_closed (k := k) R
  letI : Mono (inclusion (k := k) R).left := inferInstance
  letI : Mono (inclusion (k := k) R) := Over.mono_of_mono_left _
  apply (cancel_mono (inclusion (k := k) R)).mp
  rw [hq,schemeLift_comp]
/-- Commutativity of the whole centre group, not a field-point claim. -/
theorem schemePoints_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ object (k := k) R) : p*q = q*p := by
  letI := inclusion_closed (k := k) R
  letI : Mono (inclusion (k := k) R).left := inferInstance
  letI : Mono (inclusion (k := k) R) := Over.mono_of_mono_left _
  letI : IsMonHom (inclusion (k := k) R) := inclusion_isMonHom (k := k) R
  apply (cancel_mono (inclusion (k := k) R)).mp
  simp only [MonObj.mul_comp]
  exact (schemePoints_commute R X p (q ≫ inclusion (k := k) R)).eq

theorem group_isCommMonObj : IsCommMonObj (object (k := k) R) :=
  (isCommMonObj_iff_isMulCommutative _).mpr (fun X => ⟨⟨schemePoints_comm R X⟩⟩)

/-- Universal centrality on all scheme tests is EXACTLY the whole Gamma ideal condition. The reverse uses the affine open cover;
no field-point detection or reducedness is used. -/
theorem ideal_iff_universallyCentral (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) R) :
    ideal (k := k) R ≤ RingHom.ker (NaiveOrthogonal.affineOverHomEquiv R X p) ↔
      ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X)
        (q : Y ⟶ affine (A := k) R), Commute (f ≫ p) q := by
  constructor
  · intro hp Y f q
    have h := inclusion_universallyCentral R X (schemeLift R X p hp) Y f q
    rw [schemeLift_comp] at h
    exact h
  · intro hp
    apply Ideal.span_le.mpr
    rintro z ⟨r,ell,rfl⟩
    let a : MvPolynomial Unit k →ₐ[k] R := MvPolynomial.aeval (fun _ => equation (k := k) R r ell)
    let b : MvPolynomial Unit k →ₐ[k] R := MvPolynomial.aeval (fun _ => (0 : R))
    have he : p ≫ affineMap a = p ≫ affineMap b := by
      apply AffineSchemeTest.hom_ext
      intro T _ _ f
      have hcentral : (f ≫ p) ∈ pointSubgroup (k := k) (R := R) T := by
        intro S _ _ c q
        have h := hp (affine (A := k) S) (affineMap c ≫ f) q
        change Commute (affineMap c ≫ (f ≫ p)) q
        simpa only [Category.assoc] using h
      have hker := (mem_pointSubgroup_iff (k := k) (f ≫ p)).mp hcentral
      change (f ≫ p) ≫ affineMap a = (f ≫ p) ≫ affineMap b
      rw [← affineMap_coordinates R (f ≫ p),← affineMap_comp,← affineMap_comp]
      apply (coordinatesEquiv (MvPolynomial Unit k)).injective
      change coordinates (MvPolynomial Unit k) (affineMap ((coordinates R (f ≫ p)).comp a)) =
        coordinates (MvPolynomial Unit k) (affineMap ((coordinates R (f ≫ p)).comp b))
      simp only [coordinates_affineMap]
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      change (coordinates R (f ≫ p)) (a (MvPolynomial.X ())) =
        (coordinates R (f ≫ p)) (b (MvPolynomial.X ()))
      simp only [a,b,MvPolynomial.aeval_X,map_zero]
      exact hker (Ideal.subset_span ⟨r,ell,rfl⟩)
    have hglobal := congrArg (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial Unit k) X) he
    rw [ComponentAffine.coordinates_spec_comp,ComponentAffine.coordinates_spec_comp] at hglobal
    have hv := AlgHom.congr_fun hglobal (MvPolynomial.X ())
    change (NaiveOrthogonal.affineOverHomEquiv R X p) (equation (k := k) R r ell) = 0
    simpa only [AlgHom.comp_apply,MvPolynomial.aeval_X,map_zero,a,b] using hv

/-- All-scheme universal centrality constructs the unique
closed-centre lift, with no supplied ideal-annihilation certificate. -/
def universalLift (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X)
      (q : Y ⟶ affine (A := k) R), Commute (f ≫ p) q) : X ⟶ object (k := k) R :=
  schemeLift R X p ((ideal_iff_universallyCentral R X p).mpr hp)

theorem universalLift_comp (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X)
      (q : Y ⟶ affine (A := k) R), Commute (f ≫ p) q) :
    universalLift R X p hp ≫ inclusion (k := k) R = p := schemeLift_comp R X p _

theorem universalLift_unique (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X)
      (q : Y ⟶ affine (A := k) R), Commute (f ≫ p) q)
    (q : X ⟶ object (k := k) R) (hq : q ≫ inclusion (k := k) R = p) : q = universalLift R X p hp :=
  schemeLift_unique R X p _ q hq

end LocalDensityMass.AffineGroupCenter
