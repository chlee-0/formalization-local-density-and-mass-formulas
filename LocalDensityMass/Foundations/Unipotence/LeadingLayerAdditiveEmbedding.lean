import LocalDensityMass.Foundations.GroupSchemes.LeadingGlobalSeries
import LocalDensityMass.Foundations.Representations.CharacterImageClosed
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageFFTransport

/-! Whole last-layer Ga embeddings. Perfect characteristic two is used
only for the existing finite primitive-image faithful-flatness provider. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
universe u
namespace LocalDensityMass.WholeKernelMonomorphism
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {P G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj P] [GrpObj G] [GrpObj H]
  (p : P ⟶ G) [IsMonHom p] (f : G ⟶ H) [IsMonHom f]

/-- A whole trivial unit fibre makes the group map Mono. -/
theorem mono_of_trivial_pullback (hs : IsPullback p (toUnit _) f η[H])
    (hP : (𝟙 P : P ⟶ P)=1) : Mono f := by
  constructor
  intro X x y hxy
  have hz : (x*y⁻¹) ≫ f = 1 := by
    rw [MonObj.mul_comp,GrpObj.inv_comp,hxy,mul_inv_cancel]
  have he : (x*y⁻¹) ≫ f = toUnit X ≫ η[H] := hz
  let w := hs.lift (x*y⁻¹) (toUnit X) he
  have hw : w ≫ p=x*y⁻¹ := hs.lift_fst _ _ _
  have hw1 : w=1 := by
    calc w = w ≫ 𝟙 P := (Category.comp_id _).symm
         _ = w ≫ 1 := congrArg (fun a => w ≫ a) hP
         _ = 1 := MonObj.comp_one _
  apply mul_inv_eq_one.mp
  rw [← hw,hw1,MonObj.one_comp]
end LocalDensityMass.WholeKernelMonomorphism

namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (r : R) (hr : comultiplication (A := k) R r=1 ⊗ₜ[k] r+r ⊗ₜ[k] 1)
  [LocallyOfFiniteType (affine (A := k) R).hom]

include hr in
/-- Both old image branches give faithful flatness, including nonreduced finite images. -/
theorem whole_projection_flat_surjective :
    Flat (projection (k := k) R r).left ∧ Surjective (projection (k := k) R r).left := by
  classical
  by_cases hi : IsAlgebraic k r
  · let : Module.Finite k (algebra (k := k) R r) := finite_of_integral (k := k) R r hi.isIntegral
    exact finiteImage_projection_flat_surjective (k := k) R r hr
  · exact projection_flat_surjective_of_transcendental (k := k) R r hr hi

include hr in
/-- The image inclusion of coordinate rings is faithfully flat. -/
theorem whole_coefficient_faithfullyFlat : (algebra (k := k) R r).val.toRingHom.FaithfullyFlat :=
  (flat_and_surjective_SpecMap_iff _).mp (whole_projection_flat_surjective (k := k) R r hr)
end LocalDensityMass.PrimitiveImageAlgebra

namespace LocalDensityMass.AdditiveMonomorphismImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left]
local instance additiveImageGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance additiveImageCoordinates : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G
variable (χ : G ⟶ AdditiveGroupScheme.object k) [IsMonHom χ]
local instance additiveImageGroup : GrpObj (affine (A := k)
    (PrimitiveImageAlgebra.algebra (k := k) (NaiveOrthogonal.globalRing G) (CharacterIntersectionIdeals.value χ))) :=
  PrimitiveImageAlgebra.group _ _ (CharacterImageClosed.character_comul χ)

local instance additiveImageAffine : IsAffine (affine (A := k)
    (PrimitiveImageAlgebra.algebra (k := k) (NaiveOrthogonal.globalRing G) (CharacterIntersectionIdeals.value χ))).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The Gamma-Spec factor and one-coordinate image projection. -/
def projection : G ⟶ affine (A := k)
    (PrimitiveImageAlgebra.algebra (k := k) (NaiveOrthogonal.globalRing G) (CharacterIntersectionIdeals.value χ)) :=
  (ComponentAffine.globalIso G).hom ≫ PrimitiveImageAlgebra.projection _ (CharacterIntersectionIdeals.value χ)

/-- The Gamma-Spec group map and image projection are group maps. -/
theorem projection_group : IsMonHom (projection χ) := by
  let : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  let : IsMonHom (PrimitiveImageAlgebra.projection _ (CharacterIntersectionIdeals.value χ)) :=
    PrimitiveImageAlgebra.projection_isMonHom _ _ (CharacterImageClosed.character_comul χ)
  change IsMonHom (_ ≫ _)
  infer_instance

/-- The image retains the regular Ga map exactly. -/
theorem factor_triangle : projection χ ≫ PrimitiveImageAlgebra.inclusion _ (CharacterIntersectionIdeals.value χ)=χ := by
  rw [projection,Category.assoc,PrimitiveImageAlgebra.factor_triangle _ _ (CharacterImageClosed.character_comul χ)]
  exact CharacterImageClosed.character_expression χ

/-- Monicity of the map reflects to this same image projection. -/
theorem projection_mono [Mono χ] : Mono (projection χ) := by
  constructor
  intro X p q h
  apply (cancel_mono χ).mp
  rw [← factor_triangle χ,← Category.assoc,← Category.assoc,h]

variable [CharP k 2] [PerfectRing k 2] [LocallyOfFiniteType G.hom]
local instance additiveImageGammaFT : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
local instance additiveImageCoordinateFT : LocallyOfFiniteType (affine (A := k) (NaiveOrthogonal.globalRing G)).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The projection is flat and surjective, without reducedness or a finite base. -/
theorem projection_flat_surjective : Flat (projection χ).left ∧ Surjective (projection χ).left := by
  obtain ⟨hf,hs⟩ := PrimitiveImageAlgebra.whole_projection_flat_surjective _ _ (CharacterImageClosed.character_comul χ)
  let := hf
  let := hs
  change Flat ((ComponentAffine.globalIso G).hom.left ≫ _) ∧ Surjective ((ComponentAffine.globalIso G).hom.left ≫ _)
  exact ⟨inferInstance,inferInstance⟩

/-- A faithful Ga map identifies its source with its whole closed image. -/
theorem projection_isIso [Mono χ] : IsIso (projection χ) := by
  obtain ⟨hf,hs⟩ := projection_flat_surjective χ
  let := hf
  let := hs
  let := projection_mono χ
  let : IsIso ((Over.forget (NaiveOrthogonal.Base (A := k))).map (projection χ)) :=
    Flat.isIso_of_surjective_of_mono (projection χ).left
  exact isIso_of_reflects_iso _ (Over.forget (NaiveOrthogonal.Base (A := k)))

/-- The regular projection supplies an image Iso. -/
def imageIso [Mono χ] : G ≅ affine (A := k)
    (PrimitiveImageAlgebra.algebra (k := k) (NaiveOrthogonal.globalRing G) (CharacterIntersectionIdeals.value χ)) := by
  let := projection_isIso χ
  exact asIso (projection χ)

/-- Both group directions and both Ga triangles remain. -/
theorem imageIso_group_triangles [Mono χ] :
    IsMonHom (imageIso χ).hom ∧ IsMonHom (imageIso χ).inv ∧
    (imageIso χ).hom ≫ PrimitiveImageAlgebra.inclusion _ (CharacterIntersectionIdeals.value χ)=χ ∧
    (imageIso χ).inv ≫ χ=PrimitiveImageAlgebra.inclusion _ (CharacterIntersectionIdeals.value χ) := by
  let : IsMonHom (imageIso χ).hom := projection_group χ
  refine ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _,factor_triangle χ,?_⟩
  calc
    (imageIso χ).inv ≫ χ = (imageIso χ).inv ≫
      (projection χ ≫ PrimitiveImageAlgebra.inclusion _ (CharacterIntersectionIdeals.value χ)) :=
        congrArg (fun a => (imageIso χ).inv ≫ a) (factor_triangle χ).symm
    _ = _ := by
      change (imageIso χ).inv ≫ ((imageIso χ).hom ≫ _) = _
      rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Affine finite-type Ga group monomorphisms are closed in this case. -/
theorem closed [Mono χ] : IsClosedImmersion χ.left := by
  let := projection_isIso χ
  let := PrimitiveImageAlgebra.inclusion_closed _ _ (CharacterImageClosed.character_comul χ)
  rw [← factor_triangle χ]
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- The whole Gamma pullback of the closed map is surjective. -/
theorem coordinates_surjective [Mono χ] :
    Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) G χ) := by
  let := closed χ
  exact CharacterImageClosed.coordinates_surjective _ χ

omit [IsMonHom χ] [CharP k 2] [PerfectRing k 2] [LocallyOfFiniteType G.hom] in
/-- Polynomial evaluation retains the whole coordinate pullback. -/
theorem polynomial_triangle :
    (Polynomial.aeval (CharacterIntersectionIdeals.value χ)).comp
      (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).toAlgHom =
      NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) G χ := by
  rw [← PrimitiveGaCoordinateInjection.coordinateMap_eq]
  apply MvPolynomial.algHom_ext
  rintro ⟨i⟩
  cases i
  simp only [AffinePrimitiveAdditiveMap.coordinateMap,MvPolynomial.aeval_X]
  rfl

/-- K[T] actually generates the entire source Gamma ring in the monic case. -/
theorem polynomial_surjective [Mono χ] :
    Function.Surjective (Polynomial.aeval (CharacterIntersectionIdeals.value χ) : Polynomial k →ₐ[k] NaiveOrthogonal.globalRing G) := by
  intro x
  obtain ⟨p,hp⟩ := coordinates_surjective χ x
  refine ⟨(MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index) p,?_⟩
  exact (AlgHom.congr_fun (polynomial_triangle χ) p).trans hp

/-- The whole defining ideal, without radicalization, presents the source. -/
def polynomialQuotientIso [Mono χ] :
    (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
      Polynomial k →ₐ[k] NaiveOrthogonal.globalRing G).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing G :=
  Ideal.quotientKerAlgEquivOfSurjective (polynomial_surjective χ)

theorem polynomialQuotientIso_mk [Mono χ] (p : Polynomial k) :
    polynomialQuotientIso χ (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ p
end LocalDensityMass.AdditiveMonomorphismImage


namespace LocalDensityMass.Unitriangular.Preimage.LeadingGlobal
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance labelUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f]

/-- Consecutive stages retain their OLD coordinate label or an Iso comparison. -/
def labelled (A B : WholeCharacterIntersection.Stage G) : Prop :=
  (∃ (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}),
      A=stage f d (a::cs) ∧ B=stage f d cs) ∨
  (letI := A.group; letI := B.group;
   ∃ p : A.object ⟶ B.object, IsMonHom p ∧ IsIso p)

theorem labelled_refl (A : WholeCharacterIntersection.Stage G) : labelled f A A := by
  let := A.group
  exact Or.inr ⟨𝟙 _,inferInstance,inferInstance⟩

theorem labelled_height (d : ℕ) :
    labelled f (stage f (d+1) []) (stage f d (LeadingIntersection.indices n d)) := by
  dsimp only [labelled]
  refine Or.inr ⟨(LeadingIntersection.completeIso f d).hom,
    (LeadingIntersection.completeIso_group f d).1,
    ⟨⟨(LeadingIntersection.completeIso f d).inv,(LeadingIntersection.completeIso f d).hom_inv_id,
      (LeadingIntersection.completeIso f d).inv_hom_id⟩⟩⟩

/-- Label refinement of the proved height block, using its unchanged head cuts. -/
theorem block_labelled (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (rest : List (WholeCharacterIntersection.Stage G))
    (hrest : (stage f d [] :: rest).IsChain (labelled f)) :
    (block f d cs ++ (stage f d [] :: rest)).IsChain (labelled f) := by
  induction cs with
  | nil =>
    exact List.isChain_cons_cons.mpr ⟨labelled_refl f _,hrest⟩
  | cons a cs ih =>
    cases cs with
    | nil => exact List.isChain_cons_cons.mpr ⟨Or.inl ⟨d,[],a,rfl,rfl⟩,ih⟩
    | cons b bs => exact List.isChain_cons_cons.mpr ⟨Or.inl ⟨d,b::bs,a,rfl,rfl⟩,ih⟩

/-- The same global list retains leading labels. No new series is constructed. -/
theorem series_labelled (r : ℕ) : (series f r).IsChain (labelled f) := by
  induction r with
  | zero => exact List.isChain_singleton _
  | succ r ih =>
    obtain ⟨rest,hr⟩ := series_head f r
    rw [hr] at ih
    have hb := block_labelled f r (LeadingIntersection.indices n r) rest ih
    change (stage f (r+1) [] :: (block f r (LeadingIntersection.indices n r) ++ series f r)).IsChain (labelled f)
    rw [hr]
    cases hc : LeadingIntersection.indices n r with
    | nil =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using labelled_height f r,hb⟩
    | cons a cs =>
      rw [hc] at hb
      exact List.isChain_cons_cons.mpr ⟨by simpa only [hc] using labelled_height f r,hb⟩

/-- A group Iso preserves triviality of the whole representing Scheme. -/
theorem iso_trivial (A B : WholeCharacterIntersection.Stage G) (hA : trivial A)
    (p : A.object ⟶ B.object)
    (hp : letI := A.group; letI := B.group; IsMonHom p) [IsIso p] : trivial B := by
  let := A.group
  let := B.group
  let := hp
  change (𝟙 B.object : B.object ⟶ B.object)=1
  apply (cancel_epi p).mp
  rw [Category.comp_id,MonObj.comp_one]
  have he := congrArg (fun a => a ≫ p) hA
  simpa only [Category.id_comp,MonObj.one_comp] using he

/-- A transition out of the trivial whole stage has a literal leading-coordinate label. -/
theorem nontrivial_label (r i : ℕ) (hi : i+1 < (series f r).length)
    (hA : trivial (node f r ⟨i,by omega⟩)) (hB : ¬trivial (node f r ⟨i+1,hi⟩)) :
    ∃ (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)}),
      node f r ⟨i,by omega⟩=stage f d (a::cs) ∧ node f r ⟨i+1,hi⟩=stage f d cs := by
  have hh : labelled f (node f r ⟨i,by omega⟩) (node f r ⟨i+1,hi⟩) :=
    (List.isChain_iff_getElem.mp (series_labelled f r)) i hi
  rcases hh with h | h
  · exact h
  · obtain ⟨p,hp,hi⟩ := h
    let := hi
    exact (hB (iso_trivial _ _ hA p hp)).elim

local instance labelGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance labelDepthGroup (d : ℕ) : GrpObj (Depth.object k n d) := Depth.groupObject k n d
local instance labelDepthHom (d : ℕ) : IsMonHom (Depth.inclusion k n d) := Depth.inclusion_isMonHom k n d
local instance labelDepthClosed (d : ℕ) : IsClosedImmersion (Depth.inclusion k n d).left := Depth.inclusion_closed k n d
local instance labelDepthMono (d : ℕ) : Mono (Depth.inclusion k n d) := Over.mono_of_mono_left _
local instance labelPreimageClosed (d : ℕ) : IsClosedImmersion (Preimage.inclusion (k := k) f d).left := ClosedGroupPreimage.fst_closed f (Depth.inclusion k n d)
local instance labelPreimageGroup (d : ℕ) : GrpObj (Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Depth.inclusion k n d)

/-- The same restricted regular coordinate is Mono when its whole head cut is trivial. -/
theorem coordinate_mono (d : ℕ)
    (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (h : trivial (stage f d (a::cs))) :
    Mono ((LeadingIntersection.stage f d cs).inclusion ≫ Leading.map f d a.val.1 a.val.2) := by
  let J := LeadingIntersection.stage f d cs
  let χ := LeadingIntersection.character f d a
  let := J.group
  let := (WholeCharacterIntersection.cut J χ).group
  let := (WholeCharacterIntersection.step_geometry J χ).1
  let : IsMonHom J.inclusion := J.isMonHom
  let : IsMonHom χ.val := χ.property
  let : IsMonHom (J.inclusion ≫ χ.val) := inferInstance
  exact WholeKernelMonomorphism.mono_of_trivial_pullback
    (WholeCharacterIntersection.projection J χ) (J.inclusion ≫ χ.val)
    (WholeCharacterIntersection.step_geometry J χ).2.2 h

variable [CharP k 2] [PerfectRing k 2] [IsAffine G.left] [LocallyOfFiniteType G.hom]

/-- Source geometry gives a CLOSED Ga embedding and whole coordinate presentation. -/
theorem coordinate_closed (d : ℕ)
    (cs : List {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (a : {ij : Fin n × Fin n // ij.2.val=ij.1.val+(d+1)})
    (h : trivial (stage f d (a::cs))) :
    let J := LeadingIntersection.stage f d cs
    letI := J.group
    let χ := J.inclusion ≫ Leading.map f d a.val.1 a.val.2
    IsClosedImmersion χ.left ∧
    Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) J.object χ) ∧
    ∃ e : (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
      Polynomial k →ₐ[k] NaiveOrthogonal.globalRing J.object).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing J.object,
      ∀ p : Polynomial k, e (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p := by
  let J := LeadingIntersection.stage f d cs
  let := J.group
  let χ := J.inclusion ≫ Leading.map f d a.val.1 a.val.2
  let : IsMonHom J.inclusion := J.isMonHom
  let : IsMonHom (Leading.map f d a.val.1 a.val.2) := Leading.isMonHom f d a.val.1 a.val.2 a.property
  let : IsMonHom χ := inferInstance
  let : IsClosedImmersion J.inclusion.left := J.closed
  let inc := J.inclusion ≫ Preimage.inclusion (k := k) f d
  let : IsClosedImmersion inc.left := inferInstanceAs (IsClosedImmersion
    (J.inclusion.left ≫ (Preimage.inclusion (k := k) f d).left))
  let : IsAffine J.object.left := isAffine_of_isAffineHom inc.left
  let : LocallyOfFiniteType J.object.hom := by
    rw [← inc.w]
    infer_instance
  let : Mono χ := coordinate_mono f d cs a h
  exact ⟨AdditiveMonomorphismImage.closed χ,AdditiveMonomorphismImage.coordinates_surjective χ,
    AdditiveMonomorphismImage.polynomialQuotientIso χ,AdditiveMonomorphismImage.polynomialQuotientIso_mk χ⟩
end LocalDensityMass.Unitriangular.Preimage.LeadingGlobal

namespace LocalDensityMass.TriangularLeadingEmbedding
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] (q : G ⟶ D) [IsMonHom q]
local instance lastKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject q
local instance lastKernelAffine : IsAffine (GroupSchemeKernel.object (k := k) q).left := (GroupSchemeKernel.geometry q).1
local instance lastKernelFT : LocallyOfFiniteType (GroupSchemeKernel.object (k := k) q).hom := (GroupSchemeKernel.geometry q).2
variable {N : ℕ}
local instance lastUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f] [Mono f]
local instance lastGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance lastDepthGroup (d : ℕ) : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance lastDepthHom (d : ℕ) : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance lastDepthClosed (d : ℕ) : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance lastDepthMono (d : ℕ) : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance lastPreimageGroup (d : ℕ) : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)

/-- A nontrivial whole kernel supplies a labelled last layer and its closed Ga embedding. -/
theorem last_closed_coordinate
    (hK : (𝟙 (GroupSchemeKernel.object (k := k) q) : GroupSchemeKernel.object (k := k) q ⟶ GroupSchemeKernel.object (k := k) q) ≠ 1) :
    ∃ (i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f N).length)
      (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)}),
      Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩) ∧
      ¬Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩=Unitriangular.Preimage.LeadingGlobal.stage f d (a::cs) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩=Unitriangular.Preimage.LeadingGlobal.stage f d cs ∧
      (let J := Unitriangular.Preimage.LeadingIntersection.stage f d cs
       letI := J.group
       let χ := J.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
       IsMonHom χ ∧ Mono χ ∧ IsClosedImmersion χ.left ∧
       Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) J.object χ) ∧
       ∃ e : (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
         Polynomial k →ₐ[k] NaiveOrthogonal.globalRing J.object).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing J.object,
         ∀ p : Polynomial k, e (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p) := by
  obtain ⟨i,hi,hA,hB,hlink⟩ := TriangularLeadingGlobal.last_nontrivial q f hK
  obtain ⟨d,cs,a,heA,heB⟩ := Unitriangular.Preimage.LeadingGlobal.nontrivial_label f N i hi hA hB
  have hcut : Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.stage f d (a::cs)) := heA ▸ hA
  refine ⟨i,hi,d,cs,a,hA,hB,heA,heB,?_⟩
  let J := Unitriangular.Preimage.LeadingIntersection.stage f d cs
  let := J.group
  let : IsMonHom J.inclusion := J.isMonHom
  let : IsMonHom (Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2) :=
    Unitriangular.Preimage.Leading.isMonHom f d a.val.1 a.val.2 a.property
  exact ⟨inferInstance,Unitriangular.Preimage.LeadingGlobal.coordinate_mono f d cs a hcut,
    Unitriangular.Preimage.LeadingGlobal.coordinate_closed f d cs a hcut⟩
end LocalDensityMass.TriangularLeadingEmbedding
