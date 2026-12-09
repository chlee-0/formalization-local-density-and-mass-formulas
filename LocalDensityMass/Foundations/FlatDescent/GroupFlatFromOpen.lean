import LocalDensityMass.Foundations.FlatDescent.TranslatedFlatOpen
import LocalDensityMass.Geometry.Residual.ResidualFlatnessReduction

/-! True source-TARGET translations and geometric point lifts propagate one
nonempty flat target open. The existence of the flat open is not assumed proved. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupFlatOpen
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
variable {G H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f] [LocallyOfFiniteType H.hom]

def point (x : H.left) (hx : IsClosed ({x} : Set H.left)) : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H :=
  Over.homMk (pointOfClosedPoint H.hom x hx) (pointOfClosedPoint_comp H.hom x hx)

omit [GrpObj H] in
theorem point_value (x : H.left) (hx : IsClosed ({x} : Set H.left)) :
    (point x hx).left (IsLocalRing.closedPoint K) = x := by
  exact pointOfClosedPoint_apply H.hom x hx _

omit [IsAlgClosed K] [LocallyOfFiniteType H.hom] in
open MonObj CartesianMonoidalCategory in
theorem point_translation (p q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H) :
    p ≫ (GrpObj.mulRight (p⁻¹ * q)).hom = q := by
  have h : p ≫ (GrpObj.mulRight (p⁻¹ * q)).hom = p * (p⁻¹ * q) := by
    simp only [GrpObj.mulRight_hom,comp_lift_assoc,Category.comp_id,comp_toUnit_assoc,
      toUnit_unit,Category.id_comp,Hom.mul_def]
  rw [h,mul_inv_cancel_left]

variable {U : Scheme.{u}} (j : U ⟶ H.left) [IsOpenImmersion j]

def translated (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) : U ⟶ H.left :=
  j ≫ (GrpObj.mulRight (g ≫ f)).hom.left

omit [IsAlgClosed K] [GrpObj G] [IsMonHom f] [LocallyOfFiniteType H.hom] in
theorem translated_open (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) :
    IsOpenImmersion (translated f j g) := by
  change IsOpenImmersion (_ ≫ _)
  infer_instance

omit [IsAlgClosed K] [LocallyOfFiniteType H.hom] [IsOpenImmersion j] in
/-- The entire preimage of EACH true translated open is flat. -/
theorem translated_flat [Flat (pullback.fst j f.left)]
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) :
    Flat (pullback.fst (translated f j g) f.left) := by
  let α := (Over.forget (NaiveOrthogonal.Base (A := K))).mapIso (GrpObj.mulRight g)
  let β := (Over.forget (NaiveOrthogonal.Base (A := K))).mapIso (GrpObj.mulRight (g ≫ f))
  have hs : α.hom ≫ f.left = f.left ≫ β.hom :=
    congrArg (fun a => a.left) (AffineFieldFlat.translation_square f g)
  exact TranslatedFlatOpen.flat f.left α β hs j

variable (hp : Function.Surjective (fun g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G => g ≫ f))

include hp in
omit [GrpObj G] [IsMonHom f] in
/-- Closed-point coverage derives from the lifted translation parameter. -/
theorem covers_closed [Nonempty U] (x : H.left) (hx : IsClosed ({x} : Set H.left)) :
    ∃ g u, translated f j g u = x := by
  letI : JacobsonSpace H.left := @LocallyOfFiniteType.jacobsonSpace H.left (Spec (.of K)) H.hom inferInstance inferInstance
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨y,⟨v,hv⟩,hy⟩ := nonempty_inter_closedPoints (Z := Set.range j) ⟨j u,u,rfl⟩
    j.isOpenEmbedding.isOpen_range.isLocallyClosed
  let px := point x hx
  let py := point y hy
  obtain ⟨g,hg⟩ := hp (py⁻¹ * px)
  have h := point_translation py px
  rw [← hg] at h
  have hv' := congrArg (fun a => a.left (IsLocalRing.closedPoint K)) h
  change (GrpObj.mulRight (g ≫ f)).hom.left ((point y hy).left (IsLocalRing.closedPoint K)) =
    (point x hx).left (IsLocalRing.closedPoint K) at hv'
  have hv'' : (GrpObj.mulRight (g ≫ f)).hom.left y = x :=
    (congrArg (fun z => (GrpObj.mulRight (g ≫ f)).hom.left z)
      (point_value y hy)).symm.trans (hv'.trans (point_value x hx))
  exact ⟨g,v,(congrArg (fun z => (GrpObj.mulRight (g ≫ f)).hom.left z) hv).trans hv''⟩

include hp in
omit [GrpObj G] [IsMonHom f] in
/-- The translated opens cover ALL scheme points, by closed-complement detection. -/
theorem covers [Nonempty U] (x : H.left) : ∃ g u, translated f j g u = x := by
  letI : JacobsonSpace H.left := @LocallyOfFiniteType.jacobsonSpace H.left (Spec (.of K)) H.hom inferInstance inferInstance
  letI : ∀ g, IsOpenImmersion (translated f j g) := translated_open f j
  let V : H.left.Opens := ⨆ g, (translated f j g).opensRange
  by_contra h
  have hx : x ∉ (V : Set H.left) := by
    simpa only [V,TopologicalSpace.Opens.coe_iSup,Set.mem_iUnion,Scheme.Hom.coe_opensRange,Set.mem_range] using h
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨x,hx⟩ V.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨g,u,hu⟩ := covers_closed f j hp y hyc
  apply hy
  change y ∈ (⨆ g, (translated f j g).opensRange : H.left.Opens)
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨g,u,hu⟩

include hp in
/-- ONE nonempty flat target open suffices. No generic-flatness premise is hidden. -/
theorem flat_of_open [Nonempty U] [Flat (pullback.fst j f.left)] : Flat f.left := by
  letI : ∀ g, IsOpenImmersion (translated f j g) := translated_open f j
  let C : H.left.OpenCover := Scheme.Cover.mkOfCovers
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) (fun _ => U) (translated f j)
    (covers f j hp) (fun _ => inferInstance)
  letI : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := RingHom.Flat)
  apply IsZariskiLocalAtTarget.of_openCover (P := @Flat.{u}) C
  intro g
  change Flat (pullback.snd f.left (translated f j g))
  letI := translated_flat f j g
  rw [← pullbackSymmetry_hom_comp_fst]
  infer_instance

include hp in
/-- Exact flat-open criterion. Existence of the nonempty flat open remains explicit. -/
theorem flat_iff_nonempty_open : Flat f.left ↔ ∃ V : H.left.Opens,
    (V : Set H.left).Nonempty ∧ Flat (pullback.fst V.ι f.left) := by
  constructor
  · intro hf
    letI := hf
    refine ⟨⊤,⟨η[H].left (IsLocalRing.closedPoint K),by trivial⟩,inferInstance⟩
  · rintro ⟨V,hV,hf⟩
    letI : Nonempty V := nonempty_subtype.mpr hV
    letI := hf
    exact flat_of_open f V.ι hp

end LocalDensityMass.GroupFlatOpen
