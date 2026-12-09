import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AugmentationFibreIdeal
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.RightInvariantAffineCoordinates
import LocalDensityMass.Geometry.Smoothening.AffineFiniteHopfPieceGroup

/-! The whole unit pullback has the entire augmentation quotient as
its coordinate presentation. All scheme tests, including nonreduced tests,
are retained. No flatness or finite type of the target is required. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineAugmentationKernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]

/-- The whole identity coordinates on every scheme test. -/
theorem one_coordinates (X : Over (NaiveOrthogonal.Base (A := k))) :
    NaiveOrthogonal.affineOverHomEquiv B X (1 : X ⟶ AffineEtaleReduction.affine (A := k) B) =
      (Algebra.ofId k (NaiveOrthogonal.globalRing X)).comp (AffineEtaleReduction.counit (A := k) B) := by
  have he : AffineEtaleReduction.affineMap (AffineEtaleReduction.counit (A := k) B) =
      (1 : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) B) :=
    AffineEtaleReduction.affineMap_coordinates B _
  let t : X ⟶ AffineEtaleReduction.affine (A := k) k :=
    Over.homMk X.hom (by
      change X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = X.hom
      rw [Algebra.algebraMap_self]
      change X.hom ≫ Spec.map (𝟙 (CommRingCat.of k)) = X.hom
      rw [Spec.map_id]
      exact Category.comp_id _)
  have hu : (1 : X ⟶ AffineEtaleReduction.affine (A := k) B) =
      t ≫
        AffineEtaleReduction.affineMap (AffineEtaleReduction.counit (A := k) B) := by
    rw [he, MonObj.comp_one]
  rw [hu, ComponentAffine.coordinates_spec_comp]
  congr 1

variable {G : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left] [GrpObj G]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom f]

/-- The entire coordinate map of the GIVEN source morphism. -/
def coordinates := NaiveOrthogonal.affineOverHomEquiv B G f

def ideal : Ideal (NaiveOrthogonal.globalRing G) :=
  AugmentationFibre.ideal (coordinates f) (AffineEtaleReduction.counit (A := k) B)
abbrev Ring := NaiveOrthogonal.globalRing G ⧸ ideal f
def object := AffineEtaleReduction.affine (A := k) (Ring f)
def quotient : NaiveOrthogonal.globalRing G →ₐ[k] Ring f := Ideal.Quotient.mkₐ k _
def inclusion : object f ⟶ G :=
  AffineEtaleReduction.affineMap (quotient f) ≫ (ComponentAffine.globalIso G).inv

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] [GrpObj G] [IsMonHom f] in
/-- Exact expression, with the Gamma-Spec projection. -/
theorem expression : f = (ComponentAffine.globalIso G).hom ≫
    AffineEtaleReduction.affineMap (coordinates f) := by
  apply (NaiveOrthogonal.affineOverHomEquiv B G).injective
  rw [ComponentAffine.coordinates_spec_comp, AffineGlobalCoordinates.globalIso_coordinates,
    AlgHom.id_comp]
  rfl

omit [GrpObj G] [IsMonHom f] in
/-- Killing the entire ideal is exactly the true all-scheme identity equation. -/
theorem point_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    ideal f ≤ RingHom.ker (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
      (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔ p ≫ f = 1 := by
  rw [ideal, AugmentationFibre.factor_iff]
  rw [← (NaiveOrthogonal.affineOverHomEquiv B X).injective.eq_iff]
  conv_rhs => rw [expression f]
  rw [← Category.assoc, ComponentAffine.coordinates_spec_comp, one_coordinates]

omit [GrpObj G] [IsMonHom f] in
/-- The whole quotient inclusion lands in the unit fibre. -/
theorem inclusion_identity : inclusion f ≫ f = 1 := by
  apply (point_iff f _ (inclusion f)).mp
  have ht : inclusion f ≫ (ComponentAffine.globalIso G).hom = AffineEtaleReduction.affineMap (quotient f) :=
    (Category.assoc (AffineEtaleReduction.affineMap (quotient f))
      (ComponentAffine.globalIso G).inv (ComponentAffine.globalIso G).hom).trans
        ((congrArg (fun z => AffineEtaleReduction.affineMap (quotient f) ≫ z)
          (ComponentAffine.globalIso G).inv_hom_id).trans (Category.comp_id _))
  have he := ComponentAffine.coordinates_spec_comp (NaiveOrthogonal.globalRing G) (Ring f)
    (object f) (𝟙 _) (quotient f)
  have he' := (congrArg (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) (object f))
    (Category.id_comp (AffineEtaleReduction.affineMap (quotient f)))).symm.trans he
  have hc := (congrArg (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) (object f)) ht).trans he'
  rw [hc]
  intro r hr
  change (NaiveOrthogonal.affineOverHomEquiv (Ring f) (object f) (𝟙 _)) ((quotient f) r) = 0
  rw [show (quotient f) r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

omit [GrpObj G] [IsMonHom f] in
/-- Every identity-valued scheme point has a UNIQUE whole quotient lift. -/
theorem unique_lift (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G)
    (hp : p ≫ f = 1) : ∃! q : X ⟶ object f, q ≫ inclusion f = p := by
  let φ := NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
    (p ≫ (ComponentAffine.globalIso G).hom)
  have hi : ideal f ≤ RingHom.ker φ.toRingHom := (point_iff f X p).mpr hp
  obtain ⟨ψ,hψ,hu⟩ := AugmentationFibre.unique_factor (coordinates f)
    (AffineEtaleReduction.counit (A := k) B) φ ((AugmentationFibre.factor_iff _ _ φ).mp hi)
  let q := (NaiveOrthogonal.affineOverHomEquiv (Ring f) X).symm ψ
  have he : NaiveOrthogonal.affineOverHomEquiv (Ring f) X q = ψ :=
    (NaiveOrthogonal.affineOverHomEquiv (Ring f) X).apply_symm_apply ψ
  have hi' : inclusion f ≫ (ComponentAffine.globalIso G).hom = AffineEtaleReduction.affineMap (quotient f) :=
    (Category.assoc (AffineEtaleReduction.affineMap (quotient f))
      (ComponentAffine.globalIso G).inv (ComponentAffine.globalIso G).hom).trans
        ((congrArg (fun z => AffineEtaleReduction.affineMap (quotient f) ≫ z)
          (ComponentAffine.globalIso G).inv_hom_id).trans (Category.comp_id _))
  have hq : q ≫ inclusion f = p := by
    apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
    calc
      (q ≫ inclusion f) ≫ (ComponentAffine.globalIso G).hom =
          q ≫ AffineEtaleReduction.affineMap (quotient f) :=
        (Category.assoc _ _ _).trans (congrArg (fun z => q ≫ z) hi')
      _ = p ≫ (ComponentAffine.globalIso G).hom :=
        (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X).injective
          ((ComponentAffine.coordinates_spec_comp _ (Ring f) X q (quotient f)).trans
            ((congrArg (fun z => z.comp (quotient f)) he).trans hψ))
  refine ⟨q,hq,?_⟩
  intro q' hq'
  apply (NaiveOrthogonal.affineOverHomEquiv (Ring f) X).injective
  rw [he]
  apply hu
  have ht : (q' ≫ inclusion f) ≫ (ComponentAffine.globalIso G).hom =
      q' ≫ AffineEtaleReduction.affineMap (quotient f) :=
    (Category.assoc _ _ _).trans (congrArg (fun z => q' ≫ z) hi')
  have hs : q' ≫ AffineEtaleReduction.affineMap (quotient f) = p ≫ (ComponentAffine.globalIso G).hom :=
    ht.symm.trans (congrArg (fun z => z ≫ (ComponentAffine.globalIso G).hom) hq')
  exact (ComponentAffine.coordinates_spec_comp _ (Ring f) X q' (quotient f)).symm.trans
    (congrArg (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X) hs)

/-- Quotient-to-unit-pullback map, constructed from the whole identity square. -/
def toKernel : object f ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (inclusion f) (inclusion_identity f)
theorem toKernel_triangle : toKernel f ≫ GroupSchemeKernel.inclusion f = inclusion f :=
  GroupSchemeKernel.lift_inclusion _ _ _
def fromKernel : GroupSchemeKernel.object f ⟶ object f :=
  Classical.choose (unique_lift f _ (GroupSchemeKernel.inclusion f) (GroupSchemeKernel.inclusion_identity f))
omit [GrpObj G] [IsMonHom f] in
theorem fromKernel_triangle : fromKernel f ≫ inclusion f = GroupSchemeKernel.inclusion f :=
  (Classical.choose_spec (unique_lift f _ (GroupSchemeKernel.inclusion f)
    (GroupSchemeKernel.inclusion_identity f))).1

/-- Same whole kernel is the Spec of the entire augmentation quotient. -/
def kernelIso : object f ≅ GroupSchemeKernel.object f where
  hom := toKernel f
  inv := fromKernel f
  hom_inv_id := by
    have hu := (Classical.choose_spec (unique_lift f _ (inclusion f) (inclusion_identity f))).2
    exact (hu _ (by
      change (toKernel f ≫ fromKernel f) ≫ inclusion f = inclusion f
      rw [Category.assoc, fromKernel_triangle, toKernel_triangle])).trans
      (hu _ (Category.id_comp _)).symm
  inv_hom_id := by
    letI := GroupSchemeKernel.inclusion_mono f
    apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
    rw [Category.assoc, toKernel_triangle, fromKernel_triangle, Category.id_comp]

/-- Both scheme projections agree with the whole unit pullback. -/
theorem kernelIso_base : (kernelIso f).hom ≫ GroupSchemeKernel.baseProjection f =
    CartesianMonoidalCategory.toUnit (object f) := Subsingleton.elim _ _
end LocalDensityMass.AffineAugmentationKernel

namespace LocalDensityMass.AffineFiniteHopfPiece
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
/-- The extracted categorical counit of an finite piece is its retained
restriction, by the proved whole unit triangle. -/
theorem extracted_counit (s : Finset R) : letI := group (k := k) R s
    AffineEtaleReduction.counit (A := k) (algebra (k := k) R s) = epsilon (k := k) R s := by
  letI := group (k := k) R s
  have h := (ComponentAffine.extracted_counit (B := algebra (k := k) R s)).symm.trans
    (group_unit (k := k) R s)
  have he := Spec.map_injective h
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (algebra (k := k) R s) ⟶ CommRingCat.of k => f x) he
end LocalDensityMass.AffineFiniteHopfPiece
