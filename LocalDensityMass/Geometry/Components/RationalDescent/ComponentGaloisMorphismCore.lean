import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisGroupCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupAlgebraBasic
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisDomainCore

/-! Component labels determine the base-field projection as a
map of groups. Detection retains the entire nonreduced source. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
attribute [local instance] algebraPointGroup
local instance morphismLabelGroup : Group (Labels (K := K) E) :=
  Con.group (ComponentPointGroup.congruence (fibre (K := K) E))

/-- Base-field evaluation hom on the group labels. -/
def evaluationHom : Labels (K := K) E →* (invariantAlgebra (K := K) E →ₐ[k] K) where
  toFun c := (Pi.evalAlgHom k (fun _ : Labels (K := K) E => K) c).comp (invariantAlgebra (K := K) E).val
  map_one' := by
    apply AlgHom.ext
    intro f
    exact (counit_coefficient E f).symm
  map_mul' c d := by
    apply AlgHom.ext
    intro f
    change f.val (c*d) = Algebra.TensorProduct.productMap _ _ (delta (K := K) E f)
    rw [ComponentAffine.pairEvaluation (invariantAlgebra (K := K) E).val (pairCoordinates E)
      (fun b t x y => pairCoordinates_tmul E b t x y),delta_coefficient]

/-- The base-field projection has the same class coefficient. -/
theorem componentProjection_field_coordinates
    (p : AffineEtaleReduction.affine (A := k) K ⟶ E) :
    AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E)
      (p ≫ componentProjection (K := K) E) =
    evaluationHom E (ComponentPointGroup.projection (fibre E)
      ((ScalarFiber.pointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E).symm p)) := by
  let B := AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)
  let d := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  let π : E ⟶ B := componentProjection (K := K) E
  let q := (ScalarFiber.pointsMulEquiv d E).symm p
  let r : GeometricComponentModel.target (fibre (K := K) E) ⟶ (Over.pullback d).obj B :=
    (geometricRecoveryIso (K := K) E).hom
  have tri : GeometricComponentModel.projection (fibre (K := K) E) ≫ r =
      (Over.pullback d).map π := componentProjection_geometric_triangle (K := K) E
  have hr : r.left ≫ pullback.fst B.hom d =
      Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) :=
    geometricRecoveryIso_fst (K := K) E
  have hf : ((Over.pullback d).map π).left ≫ pullback.fst B.hom d =
      pullback.fst E.hom d ≫ π.left := by exact pullback.lift_fst _ _ _
  have hq : q.left ≫ pullback.fst E.hom d = p.left :=
    congrArg (fun f => f.left) ((ScalarFiber.pointsMulEquiv d E).apply_symm_apply p)
  have hg : q.left ≫ (GeometricComponentModel.projection (fibre (K := K) E)).left =
      (FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection (fibre E) q)).left :=
    congrArg (fun f => f.left) (GeometricComponentModel.projection_point (fibre E) q)
  have htri : q.left ≫ ((GeometricComponentModel.projection (fibre (K := K) E)).left ≫ r.left) =
      q.left ≫ ((Over.pullback d).map π).left :=
    congrArg (fun f : fibre (K := K) E ⟶ (Over.pullback d).obj B => q.left ≫ f.left) tri
  have ht : (FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection (fibre E) q)).left ≫
      Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) = p.left ≫ π.left := by
    calc
      _ = (q.left ≫ (GeometricComponentModel.projection (fibre (K := K) E)).left) ≫
          (r.left ≫ pullback.fst B.hom d) := by rw [hg,hr]
      _ = (q.left ≫ ((GeometricComponentModel.projection (fibre (K := K) E)).left ≫ r.left)) ≫
          pullback.fst B.hom d := by simp only [Category.assoc]
      _ = (q.left ≫ ((Over.pullback d).map π).left) ≫ pullback.fst B.hom d :=
        congrArg (fun f => f ≫ pullback.fst B.hom d) htri
      _ = q.left ≫ (pullback.fst E.hom d ≫ π.left) := by rw [Category.assoc,hf]
      _ = p.left ≫ π.left := by rw [← Category.assoc,hq]
  change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ π) = _
  apply AlgHom.ext
  intro f
  have hs : Spec.map (CommRingCat.ofHom
      (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ π)).toRingHom) =
      Spec.map (CommRingCat.ofHom (evaluationHom E (ComponentPointGroup.projection (fibre E) q)).toRingHom) := by
    calc
      _ = (p ≫ π).left := Spec.map_preimage _
      _ = (FiniteFunctionGroup.evaluationPoint (ComponentPointGroup.projection (fibre E) q)).left ≫
          Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) := ht.symm
      _ = _ := by
        change (𝟙 _ ≫ Spec.map (CommRingCat.ofHom
          (Pi.evalAlgHom K (fun _ : Labels (K := K) E => K) _).toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) = _
        rw [Category.id_comp,← Spec.map_comp]
        rfl
  exact congrArg (fun φ : CommRingCat.of (invariantAlgebra (K := K) E) ⟶ CommRingCat.of K => φ f)
    (Spec.map_injective hs)

/-- The field-point map is a hom, with no compatibility premise. -/
def fieldPointHom : (AffineEtaleReduction.affine (A := k) K ⟶ E) →*
    (invariantAlgebra (K := K) E →ₐ[k] K) :=
  (evaluationHom (K := K) E).comp ((ComponentPointGroup.projection (fibre (K := K) E)).comp
    (ScalarFiber.pointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := k) K) E).symm.toMonoidHom)

theorem fieldPointHom_coordinates (p : AffineEtaleReduction.affine (A := k) K ⟶ E) :
    fieldPointHom (K := K) E p =
      AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ componentProjection (K := K) E) :=
  (componentProjection_field_coordinates E p).symm


local instance morphismTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)) :=
  targetGroup (K := K) E

/-- Whole base-field target multiplication retains the delta. -/
theorem target_multiplication_tensor :
    letI := targetGroup (K := K) E
    ComponentAffine.tensorComparison (invariantAlgebra (K := K) E) ≫
      μ[invariantScheme (K := K) E] = AffineEtaleReduction.affineMap (delta (K := K) E) := by
  letI := targetGroup (K := K) E
  apply ComponentAffine.multiplication_tensor
  exact schemePoints_mul (K := K) E _

/-- Entire extracted target comultiplication equals the delta. -/
theorem target_comultiplication :
    letI := targetGroup (K := K) E
    AffineEtaleReduction.comultiplication (A := k) (invariantAlgebra (K := K) E) = delta (K := K) E := by
  letI := targetGroup (K := K) E
  have h := (ComponentAffine.extracted_comultiplication (B := invariantAlgebra (K := K) E)).symm.trans
    (target_multiplication_tensor (K := K) E)
  exact (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).symm.injective h

/-- The target unit has base-field counit coordinates. -/
theorem target_unit :
    letI := targetGroup (K := K) E
    (η[invariantScheme (K := K) E]).left = Spec.map (CommRingCat.ofHom (counit (K := K) E).toRingHom) := by
  letI := targetGroup (K := K) E
  let unit : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ invariantScheme (K := K) E :=
    Over.homMk (Spec.map (CommRingCat.ofHom (counit (K := K) E).toRingHom)) (by
      change Spec.map (CommRingCat.ofHom (counit (K := K) E).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (invariantAlgebra (K := K) E))) = 𝟙 _
      rw [← Spec.map_comp]
      have h : CommRingCat.ofHom (algebraMap k (invariantAlgebra (K := K) E)) ≫
          CommRingCat.ofHom (counit (K := K) E).toRingHom = 𝟙 (CommRingCat.of k) := by
        ext a; exact (counit (K := K) E).commutes a
      rw [h,Spec.map_id])
  have h : η[invariantScheme (K := K) E] = unit := by
    apply (schemeRepresented (K := K) E).homEquiv.injective
    change (schemeRepresented (K := K) E).homEquiv
      ((schemeRepresented (K := K) E).homEquiv.symm 1) = _
    rw [Equiv.apply_symm_apply]
    change ComponentAlgebra.pointOne (counit (K := K) E) =
      NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) _ unit
    apply AlgHom.ext
    intro b
    have hp := congrArg (fun f : CommRingCat.of (invariantAlgebra (K := K) E) ⟶
      NaiveOrthogonal.globalRing (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) => f b)
      (NaiveOrthogonal.globalHomEquiv_spec_comp (Spec (.of k))
        (.of (invariantAlgebra (K := K) E)) (.of k) (𝟙 _)
        (CommRingCat.ofHom (counit (K := K) E).toRingHom))
    exact hp.symm
  exact congrArg (fun f => f.left) h

/-- Entire extracted counit of the constructed target is the retained counit. -/
theorem target_counit :
    letI := targetGroup (K := K) E
    AffineEtaleReduction.counit (A := k) (invariantAlgebra (K := K) E) = counit (K := K) E := by
  letI := targetGroup (K := K) E
  apply AlgHom.ext
  intro b
  exact congrArg (fun f : CommRingCat.of (invariantAlgebra (K := K) E) ⟶ CommRingCat.of k => f b)
    (Spec.map_injective ((ComponentAffine.extracted_counit
      (B := invariantAlgebra (K := K) E)).symm.trans (target_unit (K := K) E)))

/-- Scalar-recovered finite targets have whole map detection on affine
finite-type sources. No reducedness of the source is required. -/
theorem invariant_scheme_maps_ext
    (X : Over (NaiveOrthogonal.Base (A := k))) [IsAffine X.left]
    [LocallyOfFiniteType X.hom] (f g : X ⟶ invariantScheme (K := K) E)
    (h : ∀ p : AffineEtaleReduction.affine (A := k) K ⟶ X, p ≫ f = p ≫ g) : f = g := by
  let f₀ : X ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) := f
  let g₀ : X ⟶ AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E) := g
  change f₀ = g₀
  let R := NaiveOrthogonal.globalRing X
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType X
  let e := ComponentAffine.globalIso X
  apply (cancel_epi e.inv).mp
  apply (AffineEtaleReduction.coordinatesEquiv (A := k) (R := invariantAlgebra (K := K) E) (T := R)).injective
  apply ComponentGeometricPoint.descended_maps_ext (scalarRecoveryEquiv (K := K) E)
  intro φ
  have hh : (AffineEtaleReduction.affineMap φ ≫ e.inv) ≫ f₀ =
      (AffineEtaleReduction.affineMap φ ≫ e.inv) ≫ g₀ := h _
  have hc := congrArg (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E)) hh
  change φ.comp (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (e.inv ≫ f₀)) =
    φ.comp (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (e.inv ≫ g₀))
  simpa only [Category.assoc,AffineEtaleReduction.coordinates_comp,
    AffineEtaleReduction.coordinates_affineMap] using hc

/-- The same projection is a group morphism over k. -/
theorem componentProjection_isMonHom :
    letI := targetGroup (K := K) E
    IsMonHom (componentProjection (K := K) E) := by
  let B := AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)
  letI : GrpObj B := targetGroup (K := K) E
  let π : E ⟶ B := componentProjection (K := K) E
  change IsMonHom π
  have hcoord (p : AffineEtaleReduction.affine (A := k) K ⟶ E) :
      fieldPointHom (K := K) E p =
        AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ π) :=
    fieldPointHom_coordinates (K := K) E p
  have hpoint (p q : AffineEtaleReduction.affine (A := k) K ⟶ E) :
      (p*q) ≫ π =
        (p ≫ π) * (q ≫ π) := by
    apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).injective
    change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) _ =
      AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) _
    rw [AffineEtaleReduction.coordinates_mul,target_comultiplication]
    change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) ((p*q) ≫ π) =
      (Algebra.TensorProduct.productMap
        (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (p ≫ π))
        (AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (q ≫ π))).comp
          (delta (K := K) E)
    have h := (fieldPointHom (K := K) E).map_mul p q
    change fieldPointHom (K := K) E (p*q) =
      (Algebra.TensorProduct.productMap (fieldPointHom (K := K) E p)
        (fieldPointHom (K := K) E q)).comp (delta (K := K) E) at h
    simpa only [hcoord] using h
  refine ⟨?_,?_⟩
  · letI : IsAffine (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
    letI : LocallyOfFiniteType (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (NaiveOrthogonal.Base (A := k))))
    apply invariant_scheme_maps_ext (K := K) E
    intro p
    change p ≫ (η[E] ≫ π) = p ≫ η[B]
    have hp : p ≫ η[E] = (1 : AffineEtaleReduction.affine (A := k) K ⟶ E) := by
      rw [Hom.one_def]
      exact congrArg (fun t => t ≫ η[E]) (Subsingleton.elim p _)
    have hb : p ≫ η[B] =
        (1 : AffineEtaleReduction.affine (A := k) K ⟶ B) := by
      rw [Hom.one_def]
      exact congrArg (fun t => t ≫ η[B]) (Subsingleton.elim p _)
    rw [← Category.assoc,hp,hb]
    apply (AffineEtaleReduction.coordinatesEquiv (invariantAlgebra (K := K) E)).injective
    change AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (1 ≫ π) =
      AffineEtaleReduction.coordinates (invariantAlgebra (K := K) E) (1 : _ ⟶ B)
    have hh := (fieldPointHom (K := K) E).map_one
    rw [hcoord] at hh
    rw [hh,AffineEtaleReduction.coordinates_one,target_counit]
    rfl
  · letI : IsAffine (E ⊗ E).left := (EtaleReduction.product_geometry E).1
    letI : LocallyOfFiniteType (E ⊗ E).hom := (EtaleReduction.product_geometry E).2
    apply invariant_scheme_maps_ext (K := K) E (E ⊗ E)
    intro p
    change p ≫ (μ[E] ≫ π) = p ≫ ((π ⊗ₘ π) ≫ μ[B])
    have hp : p ≫ μ[E] = (p ≫ fst E E) * (p ≫ snd E E) := by
      rw [Hom.mul_def,← comp_lift_assoc,lift_fst_snd]
      simp only [Category.id_comp]
    have ht : p ≫ (π ⊗ₘ π) ≫
        μ[B] =
      ((p ≫ fst E E) ≫ π) *
        ((p ≫ snd E E) ≫ π) := by
      rw [Hom.mul_def,← Category.assoc]
      apply congrArg (fun z => z ≫ μ[B])
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc,tensorHom_fst,lift_fst]
      · simp only [Category.assoc,tensorHom_snd,lift_snd]
    rw [← Category.assoc,hp,hpoint,ht]


omit [PerfectField k] [Algebra.IsAlgebraic k K] in
/-- A map factoring the geometric projection preserves groups.
The compatibility equation is used only after a factor has been constructed. -/
theorem geometric_factor_isMonHom
    (H : Over (NaiveOrthogonal.Base (A := K))) [GrpObj H] [IsAffine H.left]
    (f : fibre (K := K) E ⟶ H) [IsMonHom f]
    (g : GeometricComponentModel.target (fibre (K := K) E) ⟶ H)
    (hg : GeometricComponentModel.projection (fibre (K := K) E) ≫ g = f) : IsMonHom g := by
  let e := ComponentAffine.globalIso H
  letI : GrpObj (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing H)) := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom (f ≫ e.hom) := inferInstance
  have hm := GeometricComponentModel.factor_isMonHom (fibre (K := K) E) (f ≫ e.hom)
    (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing H) (g ≫ e.hom)) (by
      rw [AffineEtaleReduction.affineMap_coordinates,← Category.assoc,hg])
  rw [AffineEtaleReduction.affineMap_coordinates] at hm
  letI : IsMonHom (g ≫ e.hom) := hm
  letI : IsMonHom e.inv := inferInstance
  have hi : IsMonHom ((g ≫ e.hom) ≫ e.inv) := inferInstance
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hi

/-- The geometric recovery isomorphism respects the retained GROUPS.
Its triangle, not a compatibility certificate, determines the factor. -/
theorem geometricRecoveryIso_isMonHom :
    letI := targetGroup (K := K) E
    IsMonHom (geometricRecoveryIso (K := K) E).hom := by
  letI := targetGroup (K := K) E
  letI := componentProjection_isMonHom (K := K) E
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  letI : IsAffine (invariantScheme (K := K) E).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (invariantAlgebra (K := K) E))))
  letI : IsAffine ((Over.pullback b).obj (invariantScheme (K := K) E)).left := by
    exact IsAffine.of_isIso (geometricRecoveryIso (K := K) E).inv.left
  letI : IsMonHom ((Over.pullback b).map (componentProjection (K := K) E)) :=
    Functor.map.instIsMonHom _ _ _
  exact geometric_factor_isMonHom (K := K) E _ _ _ (componentProjection_geometric_triangle E)

/-- The geometric recovery inverse is a morphism of the retained groups. -/
theorem geometricRecoveryIso_inverse_isMonHom :
    letI := targetGroup (K := K) E
    IsMonHom (geometricRecoveryIso (K := K) E).inv := by
  letI := targetGroup (K := K) E
  letI := geometricRecoveryIso_isMonHom (K := K) E
  infer_instance

/-- Every geometric scheme test retains the genuine recovery group equivalence. -/
def geometricRecoveryPoints (X : Over (NaiveOrthogonal.Base (A := K))) :
    letI := targetGroup (K := K) E
    (X ⟶ GeometricComponentModel.target (fibre (K := K) E)) ≃*
      (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj
        (invariantScheme (K := K) E)) := by
  letI := targetGroup (K := K) E
  letI := geometricRecoveryIso_isMonHom (K := K) E
  exact ScalarFiber.postIsoPoints (geometricRecoveryIso (K := K) E) X

end LocalDensityMass.ComponentGalois
