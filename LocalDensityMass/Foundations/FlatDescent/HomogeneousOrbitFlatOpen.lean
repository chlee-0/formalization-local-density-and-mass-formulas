import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen

/-! The geometric translated-open reduction for a homogeneous target.
The target is not a group. Its existence, equivariance, rational transitivity,
and a nonempty flat open remain explicit. No quotient certificate is hidden. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.HomogeneousOrbitFlatOpen
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  {G Y : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G]
  [LocallyOfFiniteType Y.hom] (f : G ⟶ Y)
  (α : (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) → (G ≅ G))
  (β : (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) → (Y ≅ Y))
  (heq : ∀ g, (α g).hom ≫ f = f ≫ (β g).hom)
  (htrans : ∀ p q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ Y,
    ∃ g, p ≫ (β g).hom = q)
  {U : Scheme.{u}} (j : U ⟶ Y.left) [IsOpenImmersion j]

/-- The old open followed by a genuine target scheme isomorphism. -/
def translated (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) : U ⟶ Y.left :=
  j ≫ (β g).hom.left

omit [IsAlgClosed K] [GrpObj G] [LocallyOfFiniteType Y.hom] in
theorem translated_open (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) :
    IsOpenImmersion (translated β j g) := by
  change IsOpenImmersion (_ ≫ _)
  infer_instance

include heq in
omit [IsAlgClosed K] [GrpObj G] [LocallyOfFiniteType Y.hom] [IsOpenImmersion j] in
/-- Flatness on the whole preimage survives a source-target square. -/
theorem translated_flat [Flat (pullback.fst j f.left)]
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) :
    Flat (pullback.fst (translated β j g) f.left) := by
  let a := (Over.forget (NaiveOrthogonal.Base (A := K))).mapIso (α g)
  let b := (Over.forget (NaiveOrthogonal.Base (A := K))).mapIso (β g)
  exact TranslatedFlatOpen.flat f.left a b
    (congrArg (fun t => t.left) (heq g)) j

include htrans in
/-- Closed target points lie in translated opens. No target group law. -/
theorem covers_closed [Nonempty U] (x : Y.left) (hx : IsClosed ({x} : Set Y.left)) :
    ∃ g u, translated β j g u = x := by
  letI : JacobsonSpace Y.left := @LocallyOfFiniteType.jacobsonSpace Y.left (Spec (.of K)) Y.hom inferInstance inferInstance
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨y,⟨v,hv⟩,hy⟩ := nonempty_inter_closedPoints (Z := Set.range j)
    ⟨j u,u,rfl⟩ j.isOpenEmbedding.isOpen_range.isLocallyClosed
  obtain ⟨g,hg⟩ := htrans (GroupFlatOpen.point (H := Y) y hy) (GroupFlatOpen.point (H := Y) x hx)
  have h := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) hg
  change (β g).hom.left ((GroupFlatOpen.point y hy).left (IsLocalRing.closedPoint K)) =
    (GroupFlatOpen.point x hx).left (IsLocalRing.closedPoint K) at h
  have hxy : (β g).hom.left y = x :=
    (congrArg (fun z => (β g).hom.left z) (GroupFlatOpen.point_value (K := K) (H := Y) y hy)).symm.trans
      (h.trans (GroupFlatOpen.point_value (K := K) (H := Y) x hx))
  exact ⟨g,v,(congrArg (fun z => (β g).hom.left z) hv).trans hxy⟩

include htrans in
/-- The genuine translates cover ALL scheme points, not only closed points. -/
theorem covers [Nonempty U] (x : Y.left) : ∃ g u, translated β j g u = x := by
  letI : JacobsonSpace Y.left := @LocallyOfFiniteType.jacobsonSpace Y.left (Spec (.of K)) Y.hom inferInstance inferInstance
  letI : ∀ g, IsOpenImmersion (translated β j g) := translated_open β j
  let V : Y.left.Opens := ⨆ g, (translated β j g).opensRange
  by_contra h
  have hx : x ∉ (V : Set Y.left) := by
    simpa only [V,TopologicalSpace.Opens.coe_iSup,Set.mem_iUnion,Scheme.Hom.coe_opensRange,Set.mem_range] using h
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨x,hx⟩ V.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨g,u,hu⟩ := covers_closed β htrans j y hyc
  apply hy
  change y ∈ (⨆ g, (translated β j g).opensRange : Y.left.Opens)
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨g,u,hu⟩

include heq htrans in
/-- One nonempty flat target open gives flatness on the entire target. -/
theorem flat_of_open [Nonempty U] [Flat (pullback.fst j f.left)] : Flat f.left := by
  letI : ∀ g, IsOpenImmersion (translated β j g) := translated_open β j
  let C : Y.left.OpenCover := Scheme.Cover.mkOfCovers
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) (fun _ => U) (translated β j)
    (covers β htrans j) (fun _ => inferInstance)
  letI : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := RingHom.Flat)
  apply IsZariskiLocalAtTarget.of_openCover (P := @Flat.{u}) C
  intro g
  change Flat (pullback.snd f.left (translated β j g))
  letI := translated_flat f α β heq j g
  rw [← pullbackSymmetry_hom_comp_fst]
  infer_instance

include heq htrans in
/-- The exact conditional geometric flat-open reduction; no orbit object assumed constructed. -/
theorem flat_iff_nonempty_open : Flat f.left ↔ ∃ V : Y.left.Opens,
    (V : Set Y.left).Nonempty ∧ Flat (pullback.fst V.ι f.left) := by
  constructor
  · intro hf
    letI := hf
    refine ⟨⊤,⟨f.left (η[G].left (IsLocalRing.closedPoint K)),by trivial⟩,inferInstance⟩
  · rintro ⟨V,hV,hf⟩
    letI : Nonempty V := nonempty_subtype.mpr hV
    letI := hf
    exact flat_of_open f α β heq htrans V.ι

include heq htrans in
/-- Rational target points lift through f, from the true equivariant square. -/
theorem point_lift (q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ Y) :
    ∃ p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G, p ≫ f = q := by
  obtain ⟨g,hg⟩ := htrans (η[G] ≫ f) q
  refine ⟨η[G] ≫ (α g).hom,?_⟩
  rw [Category.assoc,heq,← Category.assoc,hg]

include heq htrans in
/-- An open image plus rational transitivity gives genuine scheme surjectivity. -/
theorem surjective_of_open_image (ho : IsOpen (Set.range f.left)) : Surjective f.left := by
  letI : JacobsonSpace Y.left := @LocallyOfFiniteType.jacobsonSpace Y.left (Spec (.of K)) Y.hom inferInstance inferInstance
  constructor
  intro x
  by_contra hx
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨x,hx⟩ ho.isClosed_compl.isLocallyClosed
  obtain ⟨p,hp⟩ := point_lift f α β heq htrans (GroupFlatOpen.point (H := Y) y hyc)
  have hv := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) hp
  change f.left (p.left (IsLocalRing.closedPoint K)) = _ at hv
  exact hy ⟨_,hv.trans (GroupFlatOpen.point_value (K := K) (H := Y) y hyc)⟩

include heq htrans in
/-- With finite presentation, the criterion supplies flat AND scheme-surjective.
It does not assert a quotient or arbitrary-algebra point surjectivity. -/
theorem flat_surjective [LocallyOfFinitePresentation f.left]
    [Nonempty U] [Flat (pullback.fst j f.left)] : Flat f.left ∧ Surjective f.left := by
  letI := flat_of_open f α β heq htrans j
  exact ⟨inferInstance,surjective_of_open_image f α β heq htrans f.left.isOpenMap.isOpen_range⟩

end LocalDensityMass.HomogeneousOrbitFlatOpen
