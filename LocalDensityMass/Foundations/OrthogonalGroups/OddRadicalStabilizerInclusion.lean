import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizerGroup
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

noncomputable section
open Module Matrix CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Module.Free k V]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- Closed inclusion into the full quadratic scheme. -/
def fixedInclusionOver : Over.mk (fixedProjection b Q r₀) ⟶ Over.mk (projection b Q) :=
  AffineEtaleReduction.affineMap (fixedQuotient b Q r₀)

theorem fixedInclusionOver_left : (fixedInclusionOver b Q r₀).left =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixedRadicalIdeal b Q r₀))) := rfl

theorem fixedInclusion_closed : IsClosedImmersion (fixedInclusionOver b Q r₀).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- Whole coordinate law for postcomposing the same inclusion. -/
theorem fixedInclusion_coordinates (X : Over (Spec (CommRingCat.of k)))
    (g : X ⟶ Over.mk (fixedProjection b Q r₀)) :
    NaiveOrthogonal.affineOverHomEquiv (Ring b Q) X (g ≫ fixedInclusionOver b Q r₀) =
      (NaiveOrthogonal.affineOverHomEquiv (FixedRadicalRing b Q r₀) X g).comp
        (fixedQuotient b Q r₀) := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (Ring b Q) ⟶ NaiveOrthogonal.globalRing X => f x)
    (NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of (Ring b Q))
      (CommRingCat.of (FixedRadicalRing b Q r₀)) g.left
      (CommRingCat.ofHom (fixedQuotient b Q r₀).toRingHom))

/-- Inclusion on every scheme test is the point-subgroup inclusion. -/
def fixedInclusionPointsHom (X : Over (Spec (CommRingCat.of k))) :
    letI := fixedGroupObject b Q r₀
    letI := groupObject b Q
    (X ⟶ Over.mk (fixedProjection b Q r₀)) →* (X ⟶ Over.mk (projection b Q)) := by
  letI := fixedGroupObject b Q r₀
  letI := groupObject b Q
  exact (schemePointsMulEquiv b Q X).symm.toMonoidHom.comp
    ((fixedPointGroup b Q r₀ (NaiveOrthogonal.globalRing X)).subtype.comp
      (fixedSchemePointsMulEquiv b Q r₀ X).toMonoidHom)

theorem fixedInclusionPointsHom_eq (X : Over (Spec (CommRingCat.of k)))
    (g : X ⟶ Over.mk (fixedProjection b Q r₀)) :
    fixedInclusionPointsHom b Q r₀ X g = g ≫ fixedInclusionOver b Q r₀ := by
  letI := fixedGroupObject b Q r₀
  letI := groupObject b Q
  apply (schemePointsMulEquiv b Q X).injective
  change (schemePointsMulEquiv b Q X) ((schemePointsMulEquiv b Q X).symm
    (fixedSchemePointsMulEquiv b Q r₀ X g).val) = _
  rw [MulEquiv.apply_symm_apply]
  change represented b Q ((NaiveOrthogonal.affineOverHomEquiv (FixedRadicalRing b Q r₀) X g).comp
    (fixedQuotient b Q r₀)) = represented b Q
      (NaiveOrthogonal.affineOverHomEquiv (Ring b Q) X (g ≫ fixedInclusionOver b Q r₀))
  rw [fixedInclusion_coordinates]

/-- Inclusion is a group morphism, proved on unit/product scheme tests. -/
theorem fixedInclusion_isMonHom :
    letI := fixedGroupObject b Q r₀
    letI := groupObject b Q
    IsMonHom (fixedInclusionOver b Q r₀) := by
  letI := fixedGroupObject b Q r₀
  letI := groupObject b Q
  constructor
  · have h := (fixedInclusionPointsHom b Q r₀ (𝟙_ (Over (Spec (CommRingCat.of k))))).map_one
    simp only [fixedInclusionPointsHom_eq, Hom.one_def] at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let G := Over.mk (fixedProjection b Q r₀)
    have h := (fixedInclusionPointsHom b Q r₀ (G ⊗ G)).map_mul
      (fst G G) (snd G G)
    simp only [fixedInclusionPointsHom_eq] at h
    have ht : lift (fst G G ≫ fixedInclusionOver b Q r₀)
        (snd G G ≫ fixedInclusionOver b Q r₀) =
        fixedInclusionOver b Q r₀ ⊗ₘ fixedInclusionOver b Q r₀ :=
      lift_fst_comp_snd_comp (fixedInclusionOver b Q r₀) (fixedInclusionOver b Q r₀)
    simp only [Hom.mul_def, lift_fst_snd, Category.id_comp] at h
    change μ[G] ≫ fixedInclusionOver b Q r₀ =
      lift (fst G G ≫ fixedInclusionOver b Q r₀) (snd G G ≫ fixedInclusionOver b Q r₀) ≫
        μ[Over.mk (projection b Q)] at h
    rw [ht] at h
    exact h

/-- Both group units commute with the fixed-vector inclusion. -/
theorem fixedInclusion_unit :
    letI := fixedGroupObject b Q r₀
    letI := groupObject b Q
    η[Over.mk (fixedProjection b Q r₀)] ≫ fixedInclusionOver b Q r₀ =
      η[Over.mk (projection b Q)] := by
  letI := fixedGroupObject b Q r₀
  letI := groupObject b Q
  letI := fixedInclusion_isMonHom b Q r₀
  exact IsMonHom.one_hom (fixedInclusionOver b Q r₀)

/-- Inverse maps commute, with the two inverse matrices retained. -/
theorem fixedInclusion_inv :
    letI := fixedGroupObject b Q r₀
    letI := groupObject b Q
    GrpObj.inv ≫ fixedInclusionOver b Q r₀ = fixedInclusionOver b Q r₀ ≫ GrpObj.inv := by
  letI := fixedGroupObject b Q r₀
  letI := groupObject b Q
  letI := fixedInclusion_isMonHom b Q r₀
  exact GrpObj.inv_hom (fixedInclusionOver b Q r₀)
/-- Own finite type over the base-field supplies finite presentation for lifting. -/
theorem fixedFinitePresentation : Algebra.FinitePresentation k (FixedRadicalRing b Q r₀) :=
  Algebra.FinitePresentation.of_finiteType.mp (fixedFiniteType b Q r₀)
end LocalDensityMass.QuadraticOrthogonal
