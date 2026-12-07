import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageScheme
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstPrimitive

/-! Primitive images of whole closed subgroups of the constructed E.
Nonreduced subgroup geometry is retained;image faithful flatness is not supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance imageGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance imageAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance imageCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance imageSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance imageFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ centralElementaryObject G) [IsMonHom j] [IsClosedImmersion j.left]

/-- Closed embedding restricts to every whole closed subgroup.
No smooth/reduced/connected subgroup input. -/
theorem centralClosedSubgroupGamma_unitriangular :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ d : ℕ, ∃ f : AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N) ⟶ Unitriangular.object κ d,
      IsClosedImmersion f.left ∧ (letI := Unitriangular.groupObject κ d; IsMonHom f) := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  obtain ⟨d,g,hg,hmon⟩ := centralElementaryGamma_unitriangular G hG
  letI := Unitriangular.groupObject κ d
  letI := hg
  letI := hmon
  let eN := ComponentAffine.globalIso N
  let eE := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom eN.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom eN.inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom eE.hom := CategoryTheory.isMonHom_ofIso _
  refine ⟨d,eN.inv ≫ j ≫ eE.hom ≫ g,?_,?_⟩
  · change IsClosedImmersion (_ ≫ _ ≫ _ ≫ _)
    infer_instance
  · infer_instance

/-- Nontrivial whole subgroup supplies nonzero primitive via least matrix
gap. This includes infinitesimal groups and does not assume positive dimension. -/
theorem centralClosedSubgroupGamma_exists_nonzero_primitive
    (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧ Bialgebra.IsPrimitiveElem κ r := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
  obtain ⟨d,g,hg,hmon⟩ := centralClosedSubgroupGamma_unitriangular G hG j
  letI := Unitriangular.groupObject κ d
  letI := hg
  letI := hmon
  letI : Mono g := Over.mono_of_mono_left _
  apply Unitriangular.exists_nonzero_primitive _ g
  intro he
  let e := ComponentAffine.globalIso N
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom _
  have ht := congrArg (fun p => e.hom ≫ p ≫ e.inv) he
  apply hN
  simpa only [Category.id_comp,Iso.hom_inv_id,MonObj.comp_one,MonObj.one_comp] using ht

/-- A nontrivial whole closed subgroup constructs its primitive
image group,closed Ga inclusion and factor;finite image when its primitive
is integral. The Ga-branch projection is faithfully flat;finite nonreduced image FF remains open. -/
theorem centralClosedSubgroup_exists_primitive_image (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ (H : Over (NaiveOrthogonal.Base (A := κ))) (gH : GrpObj H),
        letI := gH
        ∃ (q : N ⟶ H) (i : H ⟶ AdditiveGroupScheme.object κ),
          IsMonHom q ∧ IsMonHom i ∧ IsClosedImmersion i.left ∧
          q ≫ i = (ComponentAffine.globalIso N).hom ≫ AffinePrimitiveAdditiveMap.map _ r ∧
          (IsFinite H.hom ∨ ∃ e : H ≅ AdditiveGroupScheme.object κ,
            e.hom = i ∧ IsMonHom e.hom ∧ IsMonHom e.inv ∧
              (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat) ∧
          (∀ (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ N),
            p ≫ q = 1 ↔ p ≫ (ComponentAffine.globalIso N).hom ≫ AffinePrimitiveAdditiveMap.map _ r = 1) := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (NaiveOrthogonal.globalRing N))))
  letI : LocallyOfFiniteType N.hom := by
    rw [← j.w]
    infer_instance
  letI : Algebra.FiniteType κ (NaiveOrthogonal.globalRing N) := ComponentAffine.globalFiniteType N
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
  letI : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
  obtain ⟨r,hr,hp⟩ := centralClosedSubgroupGamma_exists_nonzero_primitive G hG j hN
  let hδ := (AffineHopf.primitive_iff (NaiveOrthogonal.globalRing N) r).mp hp
  let H := AffineEtaleReduction.affine (A := κ) (PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r)
  letI : IsAffine H.left := inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r))))
  let gH : GrpObj H := PrimitiveImageAlgebra.group (k := κ) _ r hδ
  letI := gH
  let e := ComponentAffine.globalIso N
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r) :=
    PrimitiveImageAlgebra.projection_isMonHom (k := κ) _ r hδ
  let q := e.hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  let i := PrimitiveImageAlgebra.inclusion (k := κ) (NaiveOrthogonal.globalRing N) r
  have hcases : IsFinite H.hom ∨ ∃ z : H ≅ AdditiveGroupScheme.object κ,
      z.hom = i ∧ IsMonHom z.hom ∧ IsMonHom z.inv ∧
        (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat := by
    rcases PrimitiveImageAlgebra.finite_or_ga_faithful_projection (k := κ) _ r hδ with hfin | ⟨z,hzi,hzm,hzinv,hff⟩
    · exact Or.inl hfin
    · refine Or.inr ⟨z,hzi,hzm,hzinv,?_⟩
      obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mpr hff
      letI : Flat (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r).left := hf
      letI : Surjective (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r).left := hs
      apply (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
      change Flat (e.hom.left ≫ _) ∧ Surjective (e.hom.left ≫ _)
      exact ⟨inferInstance,inferInstance⟩
  refine ⟨r,hr,H,gH,q,i,inferInstance,PrimitiveImageAlgebra.inclusion_isMonHom (k := κ) _ r hδ,
    PrimitiveImageAlgebra.inclusion_closed (k := κ) _ r hδ,?_,hcases,?_⟩
  · dsimp only [q,i]
    rw [Category.assoc,PrimitiveImageAlgebra.factor_triangle (k := κ) _ r hδ]
  · intro X p
    simpa only [q,Category.assoc] using
      PrimitiveImageAlgebra.whole_kernel_iff (k := κ) _ r hδ X (p ≫ e.hom)
end LocalDensityMass.AffineCenter
