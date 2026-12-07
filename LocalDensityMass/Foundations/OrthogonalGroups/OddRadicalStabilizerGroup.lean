import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizer

/-! The fixed-vector quotient represents the full quadratic
points fixing r₀, on every algebra and every scheme test. -/
noncomputable section
open Matrix Module CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace LocalDensityMass.AffineFixedRepresentability
universe u v
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Affine Hom equivalence transports an algebra representation on all schemes. -/
def schemeRepresentation
    (F : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u})
    (e : ∀ X, (R →ₐ[k] NaiveOrthogonal.globalRing X) ≃ F.obj (op X))
    (he : ∀ {X Y} (f : X ⟶ Y) (a : R →ₐ[k] NaiveOrthogonal.globalRing Y),
      e X ((NaiveOrthogonal.globalPullback f).comp a) = F.map f.op (e Y a)) :
    (F ⋙ forget GrpCat).RepresentableBy
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv R X).trans (e X)
  homEquiv_comp f g :=
    (congrArg (e _) (NaiveOrthogonal.affineOverHomEquiv_comp R f g)).trans (he f _)

open scoped CategoryTheory.MonObj
/-- The represented group law gives its point multiplication equivalence. -/
def pointsMulEquiv {C : Type v} [Category.{u} C] [CartesianMonoidalCategory C]
    (G : C) (F : Cᵒᵖ ⥤ GrpCat.{u}) (α : (F ⋙ forget GrpCat).RepresentableBy G) (X : C) :
    letI := GrpObj.ofRepresentableBy G F α
    (X ⟶ G) ≃* F.obj (op X) := by
  letI := GrpObj.ofRepresentableBy G F α
  exact { toEquiv := α.homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy G F α).hom.app (op X)).hom.map_mul }
/-- Represented unit equation, with its group instance retained internally. -/
theorem points_one {C : Type v} [Category.{u} C] [CartesianMonoidalCategory C]
    (G : C) (F : Cᵒᵖ ⥤ GrpCat.{u}) (α : (F ⋙ forget GrpCat).RepresentableBy G) (X : C) :
    letI := GrpObj.ofRepresentableBy G F α
    α.homEquiv (1 : X ⟶ G) = 1 := by
  letI := GrpObj.ofRepresentableBy G F α
  exact (pointsMulEquiv G F α X).map_one
end LocalDensityMass.AffineFixedRepresentability

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Module.Free k V]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Full points fixing the vector. No reducedness or radical premise. -/
def fixedPointGroup (T : Type u) [CommRing T] [Algebra k T] :
    Subgroup (pointGroup b Q T) where
  carrier := {g | NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀}
  one_mem' := by
    change Matrix.toLin (b.baseChange T) (b.baseChange T) 1 (1 ⊗ₜ[k] r₀) = _
    rw [Matrix.toLin_one]; rfl
  mul_mem' {g h} hg hh := by
    change NaiveOrthogonal.linearEquiv 0 (b.baseChange T) (g.val * h.val) _ = _
    rw [NaiveOrthogonal.linearEquiv_mul]
    change NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val (1 ⊗ₜ[k] r₀) = _ at hg
    change NaiveOrthogonal.linearEquiv 0 (b.baseChange T) h.val (1 ⊗ₜ[k] r₀) = _ at hh
    simp only [LinearEquiv.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    change (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val).symm _ = _
    have h := congrArg (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val).symm hg
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm

variable {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

/-- Both full inverse matrices are preserved by the coefficient map. -/
def fixedPointMap (φ : T →ₐ[k] U) : fixedPointGroup b Q r₀ T →* fixedPointGroup b Q r₀ U where
  toFun g := ⟨pointMap b Q φ g.val, by
    change Matrix.toLin (b.baseChange U) (b.baseChange U) (g.val.val.matrix.map φ)
      (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀
    rw [← action_natural_tmul]
    change ScalarExtension.map φ
      (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val.val (1 ⊗ₜ[k] r₀)) = _
    rw [g.property]
    simp only [ScalarExtension.map_tmul, map_one]⟩
  map_one' := Subtype.ext ((pointMap b Q φ).map_one)
  map_mul' g h := Subtype.ext ((pointMap b Q φ).map_mul g.val h.val)

/-- The exact full-ring quotient map. -/
def fixedQuotient : Ring b Q →ₐ[k] FixedRadicalRing b Q r₀ :=
  Ideal.Quotient.mkₐ k (fixedRadicalIdeal b Q r₀)

/-- Both directions of the all-algebra fixed-vector quotient representation. -/
def fixedRepresented : (FixedRadicalRing b Q r₀ →ₐ[k] T) ≃ fixedPointGroup b Q r₀ T where
  toFun f := ⟨represented b Q (f.comp (fixedQuotient b Q r₀)),
    (fixedRadicalIdeal_le_ker_iff b Q r₀ _).mp (by
      intro x hx
      change f (Ideal.Quotient.mk (fixedRadicalIdeal b Q r₀) x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])⟩
  invFun g := Ideal.Quotient.liftₐ (fixedRadicalIdeal b Q r₀) ((represented b Q).symm g.val)
    (fun x hx => ((fixedRadicalIdeal_le_ker_iff b Q r₀ _).mpr (by
      rw [Equiv.apply_symm_apply]; exact g.property)) hx)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro x
    change ((represented b Q).symm (represented b Q (f.comp (fixedQuotient b Q r₀)))) x = _
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv g := by
    apply Subtype.ext
    change represented b Q ((Ideal.Quotient.liftₐ _ ((represented b Q).symm g.val) _).comp
      (fixedQuotient b Q r₀)) = g.val
    apply (congrArg (represented b Q) (show _ = (represented b Q).symm g.val from ?_)).trans
      ((represented b Q).apply_symm_apply g.val)
    ext x; rfl

/-- The representation's full-point projection, retaining both matrices. -/
theorem fixedRepresented_val (f : FixedRadicalRing b Q r₀ →ₐ[k] T) :
    (fixedRepresented b Q r₀ f).val = represented b Q (f.comp (fixedQuotient b Q r₀)) := rfl

/-- Every coefficient map commutes with the entire representation. -/
theorem fixedRepresented_natural (φ : T →ₐ[k] U) (f : FixedRadicalRing b Q r₀ →ₐ[k] T) :
    fixedRepresented b Q r₀ (φ.comp f) = fixedPointMap b Q r₀ φ (fixedRepresented b Q r₀ f) := by
  apply Subtype.ext
  change represented b Q ((φ.comp f).comp (fixedQuotient b Q r₀)) =
    pointMap b Q φ (represented b Q (f.comp (fixedQuotient b Q r₀)))
  rw [← represented_natural]
  rfl

/-- Fixed-vector quotient's finite type, derived internally. -/
theorem fixedFiniteType : Algebra.FiniteType k (FixedRadicalRing b Q r₀) := by
  letI : Algebra.FiniteType k (Ring b Q) := finiteType b Q
  infer_instance

/-- Its counit represents the full identity point. -/
def fixedIdentityCoordinateMap : FixedRadicalRing b Q r₀ →ₐ[k] T :=
  (fixedRepresented b Q r₀).symm 1

/-- Whole counit equation, not only a coordinate calculation. -/
theorem fixedIdentityCoordinateMap_comp :
    (fixedIdentityCoordinateMap (T := T) b Q r₀).comp (fixedQuotient b Q r₀) =
      identityCoordinateMap b Q := by
  apply (represented b Q).injective
  have h := congrArg Subtype.val ((fixedRepresented b Q r₀).apply_symm_apply
    (1 : fixedPointGroup b Q r₀ T))
  exact h.trans ((represented b Q).apply_symm_apply 1).symm

/-- Affine scheme of the same explicit fixed-vector ring. -/
def fixedProjection : Spec (CommRingCat.of (FixedRadicalRing b Q r₀)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (FixedRadicalRing b Q r₀)))

theorem fixedProjection_locallyOfFiniteType : LocallyOfFiniteType (fixedProjection b Q r₀) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (fixedFiniteType b Q r₀)

/-- Fixed-vector point groups on all scheme tests. -/
def fixedPointPresheaf : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (fixedPointGroup b Q r₀ (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (fixedPointMap b Q r₀ (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext j k <;>
      simp [fixedPointMap, pointMap, NaiveOrthogonal.Point.map, NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext j k <;>
      simp [fixedPointMap, pointMap, NaiveOrthogonal.Point.map, NaiveOrthogonal.globalPullback] <;> rfl

/-- Affine representation on all schemes, not just field points. -/
def fixedSchemeRepresented : (fixedPointPresheaf b Q r₀ ⋙ forget GrpCat).RepresentableBy
    (Over.mk (fixedProjection b Q r₀)) :=
  AffineFixedRepresentability.schemeRepresentation (fixedPointPresheaf b Q r₀)
    (fun _ => fixedRepresented b Q r₀)
    (fun f a => fixedRepresented_natural b Q r₀ (NaiveOrthogonal.globalPullback f) a)

attribute [local instance] Over.cartesianMonoidalCategory
/-- Group object of the fixed-vector quotient, derived from all tests. -/
@[instance_reducible]
def fixedGroupObject : GrpObj (Over.mk (fixedProjection b Q r₀)) :=
  GrpObj.ofRepresentableBy _ (fixedPointPresheaf b Q r₀) (fixedSchemeRepresented b Q r₀)

open scoped CategoryTheory.MonObj
/-- Scheme group points retain the entire fixed-vector point group. -/
def fixedSchemePointsMulEquiv (X : Over (Spec (CommRingCat.of k))) :
    letI := fixedGroupObject b Q r₀
    (X ⟶ Over.mk (fixedProjection b Q r₀)) ≃* (fixedPointPresheaf b Q r₀).obj (op X) := by
  letI := fixedGroupObject b Q r₀
  exact AffineFixedRepresentability.pointsMulEquiv (Over.mk (fixedProjection b Q r₀))
    (fixedPointPresheaf b Q r₀) (fixedSchemeRepresented b Q r₀) X

/-- Whole application law for the represented scheme group equivalence. -/
theorem fixedSchemePointsMulEquiv_apply (X : Over (Spec (CommRingCat.of k)))
    (f : X ⟶ Over.mk (fixedProjection b Q r₀)) :
    fixedSchemePointsMulEquiv b Q r₀ X f =
      fixedRepresented b Q r₀
        (NaiveOrthogonal.affineOverHomEquiv (FixedRadicalRing b Q r₀) X f) := rfl

/-- Name the group-unit point before any affine-coordinate conversion. -/
def fixedSchemeUnit (X : Over (Spec (CommRingCat.of k))) : X ⟶ Over.mk (fixedProjection b Q r₀) := by
  letI := fixedGroupObject b Q r₀
  exact 1

theorem fixedSchemeUnit_eq_one (X : Over (Spec (CommRingCat.of k))) :
    letI := fixedGroupObject b Q r₀
    fixedSchemeUnit b Q r₀ X = (1 : X ⟶ Over.mk (fixedProjection b Q r₀)) := rfl

/-- Scheme unit on every test has the whole fixed counit. -/
theorem fixedSchemeUnit_coordinates (X : Over (Spec (CommRingCat.of k))) :
    NaiveOrthogonal.affineOverHomEquiv (FixedRadicalRing b Q r₀) X
      (fixedSchemeUnit b Q r₀ X) = fixedIdentityCoordinateMap b Q r₀ := by
  apply (fixedRepresented b Q r₀).injective
  have h := AffineFixedRepresentability.points_one (Over.mk (fixedProjection b Q r₀))
    (fixedPointPresheaf b Q r₀) (fixedSchemeRepresented b Q r₀) X
  change fixedRepresented b Q r₀
    (NaiveOrthogonal.affineOverHomEquiv (FixedRadicalRing b Q r₀) X (fixedSchemeUnit b Q r₀ X)) =
      (1 : fixedPointGroup b Q r₀ (NaiveOrthogonal.globalRing X)) at h
  exact h.trans ((fixedRepresented b Q r₀).apply_symm_apply 1).symm

end LocalDensityMass.QuadraticOrthogonal
