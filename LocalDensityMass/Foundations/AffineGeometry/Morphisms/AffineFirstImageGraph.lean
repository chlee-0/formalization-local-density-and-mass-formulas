import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineFirstImageKernel
import LocalDensityMass.Foundations.Unipotence.SchemeCocycleExtension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphPushout
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterCocycleGroup

/-! The first-image quotient supplies its bottom cocycle
group,whole graph kernel and lower Ga extension. No bottom certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineFirstImageGraph
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance graphGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- The positive multiplication defect uses both group diagrams. -/
theorem defect_comp {G G' : Over (NaiveOrthogonal.Base (A := k))}
    [GrpObj G] [GrpObj G'] [IsCommMonObj G] [IsCommMonObj G']
    (e : G ⟶ G') [IsMonHom e] (t : G' ⟶ AdditiveGroupScheme.object k) :
    (e ⊗ₘ e) ≫ KernelCharacterMultiplicationDefect.map t =
      KernelCharacterMultiplicationDefect.map (e ≫ t) := by
  rw [KernelCharacterMultiplicationDefect.map,KernelCharacterMultiplicationDefect.point_comp,
    tensorHom_fst,tensorHom_snd]
  simp only [KernelCharacterMultiplicationDefect.map,KernelCharacterMultiplicationDefect.point,
    ← Category.assoc,MonObj.mul_comp]

variable (B : Type u) [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [IsCommMonObj G]
  [GrpObj (affine (A := k) B)] (q : G ⟶ affine (A := k) B) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
local instance graphKernel : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
variable (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object k) [hφ : IsMonHom φ]

include hff hφ in
/-- Same source and same whole kernel retain both triangles. -/
theorem normalized_on_source :
    IsCommMonObj (affine (A := k) B) ∧
      ∃ t : G ⟶ AdditiveGroupScheme.object k,
        η[G] ≫ t = η[AdditiveGroupScheme.object k] ∧ GroupSchemeKernel.inclusion q ≫ t = φ ∧
        ∃ c : affine (A := k) B ⊗ affine (A := k) B ⟶ AdditiveGroupScheme.object k,
          (q ⊗ₘ q) ≫ c = KernelCharacterMultiplicationDefect.map t ∧ SchemeAdditiveCocycle.Normalized c := by
  letI : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G
  letI : IsMonHom (ComponentAffine.globalIso G).hom := AffineExtensionCoordinates.hom_isMonHom G
  letI : IsCommMonObj (affine (A := k) (NaiveOrthogonal.globalRing G)) :=
    AffineExtensionCoordinates.commutative G
  letI := AffineFirstImageKernel.scalarAlgebra B q
  letI := AffineFirstImageKernel.scalarTower B q
  letI : GrpObj (GroupSchemeKernel.object q) := AffineFirstImageKernel.originalKernelGroup B q
  letI : IsMonHom φ := hφ
  obtain ⟨hH,t,ht,hn,c,hd,hc⟩ := AffineFirstImageKernel.exists_normalized B q hff φ
  refine ⟨hH,(ComponentAffine.globalIso G).hom ≫ t,?_,?_,c,?_,hc⟩
  · simpa only [← Category.assoc] using
      (congrArg (fun a => a ≫ t) (IsMonHom.one_hom (ComponentAffine.globalIso G).hom)).trans ht
  · simpa only [Category.assoc] using hn
  · rw [← AffineFirstImageKernel.projection_triangle B q,← tensorHom_comp_tensorHom,Category.assoc,hd]
    exact defect_comp (ComponentAffine.globalIso G).hom t

include hff in
/-- The top cover gives both scheme properties and canonical Gamma FF. -/
theorem graph_faithfullyFlat (t : G ⟶ AdditiveGroupScheme.object k) :
    Flat (GaGraphQuotientScheme.map q t).left ∧ Surjective (GaGraphQuotientScheme.map q t).left ∧
      (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map q t)).toRingHom.FaithfullyFlat := by
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q.left).mpr hff
  obtain ⟨hQf,hQs⟩ := GaGraphQuotientScheme.flat_surjective q t hf hs
  letI : IsAffine (G ⊗ AdditiveGroupScheme.object k).left := GaGraphQuotientScheme.product_affine
  letI : IsAffine (affine (A := k) B ⊗ AdditiveGroupScheme.object k).left := GaGraphQuotientScheme.product_affine
  exact ⟨hQf,hQs,(Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hQf,hQs⟩⟩

include hff hφ in
/-- Normalized coordinate and cocycle construct the entire bottom diagram. -/
theorem exists_groupExtension :
    ∃ hH : IsCommMonObj (affine (A := k) B),
      letI := hH
      ∃ t : G ⟶ AdditiveGroupScheme.object k,
        η[G] ≫ t = η[AdditiveGroupScheme.object k] ∧ GroupSchemeKernel.inclusion q ≫ t = φ ∧
        ∃ c : affine (A := k) B ⊗ affine (A := k) B ⟶ AdditiveGroupScheme.object k,
          (q ⊗ₘ q) ≫ c = KernelCharacterMultiplicationDefect.map t ∧
          ∃ hc : SchemeAdditiveCocycle.Normalized c,
            letI : GrpObj (affine (A := k) B ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
            letI : MonObj (affine (A := k) B ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
            IsCommMonObj (affine (A := k) B ⊗ AdditiveGroupScheme.object k) ∧
              IsMonHom (GaGraphQuotientScheme.map q t) ∧
              IsMonHom (fst (affine (A := k) B) (AdditiveGroupScheme.object k)) ∧
              IsMonHom (SchemeCocycleGroup.inclusion (H := affine (A := k) B)) ∧
              IsPullback (SchemeCocycleGroup.inclusion (H := affine (A := k) B)) (toUnit _)
                (fst (affine (A := k) B) (AdditiveGroupScheme.object k)) η[affine (A := k) B] ∧
              (NaiveOrthogonal.globalPullback (fst (affine (A := k) B) (AdditiveGroupScheme.object k))).toRingHom.FaithfullyFlat ∧
              Flat (GaGraphQuotientScheme.map q t).left ∧ Surjective (GaGraphQuotientScheme.map q t).left ∧
              (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map q t)).toRingHom.FaithfullyFlat ∧
              IsPullback (GaGraphPushout.graph (GroupSchemeKernel.inclusion q) φ) (toUnit _)
                (GaGraphQuotientScheme.map q t) η[affine (A := k) B ⊗ AdditiveGroupScheme.object k] ∧
              ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map q t =
                SchemeCocycleGroup.inclusion (H := affine (A := k) B) ∧
              GroupSchemeKernel.inclusion q ≫ ProductQuotientWittFactor.left ≫ GaGraphQuotientScheme.map q t =
                φ ≫ SchemeCocycleGroup.inclusion (H := affine (A := k) B) ∧
              AffineGraphPushout.Universal (GroupSchemeKernel.inclusion q) φ (GaGraphQuotientScheme.map q t) := by
  obtain ⟨hH,t,ht,hn,c,hd,hc⟩ := normalized_on_source B q hff φ
  letI : IsCommMonObj (affine (A := k) B) := hH
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  refine ⟨hH,t,ht,hn,c,hd,hc,?_⟩
  letI : GrpObj (affine (A := k) B ⊗ AdditiveGroupScheme.object k) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (affine (A := k) B ⊗ AdditiveGroupScheme.object k) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  letI : IsMonHom (GaGraphQuotientScheme.map q t) := KernelCharacterCocycleGroup.map_isMonHom q t c hc hd ht
  letI : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
  have hk : IsPullback (GroupSchemeKernel.inclusion q) (toUnit _) q η[affine (A := k) B] :=
    (show pullback.snd q η[affine (A := k) B] = toUnit (GroupSchemeKernel.object q) from
      Subsingleton.elim _ _) ▸ IsPullback.of_hasPullback q η[affine (A := k) B]
  have hr : ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map q t =
      SchemeCocycleGroup.inclusion (H := affine (A := k) B) := GaGraphQuotientScheme.right_triangle q t ht
  have hl : GroupSchemeKernel.inclusion q ≫ ProductQuotientWittFactor.left ≫ GaGraphQuotientScheme.map q t =
      φ ≫ SchemeCocycleGroup.inclusion (H := affine (A := k) B) := by
    have hlf : ProductQuotientWittFactor.left (G := G) ≫ fst G (AdditiveGroupScheme.object k) = 𝟙 G := lift_fst _ _
    have hls : ProductQuotientWittFactor.left (G := G) ≫ snd G (AdditiveGroupScheme.object k) = 1 := lift_snd _ _
    have hif : SchemeCocycleGroup.inclusion (H := affine (A := k) B) ≫ fst _ _ = 1 := lift_fst _ _
    have his : SchemeCocycleGroup.inclusion (H := affine (A := k) B) ≫ snd _ _ = 𝟙 _ := lift_snd _ _
    have hLf : ProductQuotientWittFactor.left (G := G) ≫ GaGraphQuotientScheme.map q t ≫ fst _ _ = q := by
      rw [GaGraphQuotientScheme.map_fst,← Category.assoc,hlf,Category.id_comp]
    have hLs : ProductQuotientWittFactor.left (G := G) ≫ GaGraphQuotientScheme.map q t ≫ snd _ _ = t := by
      rw [GaGraphQuotientScheme.map_snd,MonObj.comp_mul,← Category.assoc,hlf,hls,Category.id_comp,mul_one]
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc,hLf,hif,MonObj.comp_one] using GroupSchemeKernel.inclusion_identity q
    · simpa only [Category.assoc,hLs,his,Category.comp_id] using hn
  obtain ⟨hQf,hQs,hQ⟩ := graph_faithfullyFlat B q hff t
  letI : IsAffine (affine (A := k) B ⊗ AdditiveGroupScheme.object k).left := GaGraphQuotientScheme.product_affine
  have hGraph := KernelCharacterCocycleGroup.graph_isPullback q t c hc (GroupSchemeKernel.inclusion q) hk φ hn
  exact ⟨SchemeCocycleGroup.isCommMonObj c hc,inferInstance,
    SchemeCocycleGroup.projection_isMonHom c hc,SchemeCocycleGroup.inclusion_isMonHom c hc,
    SchemeCocycleGroup.inclusion_isPullback,SchemeCocycleGroup.projection_gamma_faithfullyFlat,
    hQf,hQs,hQ,hGraph,hr,hl,
    AffineGraphPushout.universal (GroupSchemeKernel.inclusion q) φ (GaGraphQuotientScheme.map q t) hQ hGraph⟩
end LocalDensityMass.AffineFirstImageGraph
