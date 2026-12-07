import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen
import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood

/-! Dense group images suffice to translate one flat open over a
closed field. Rational points are constructed in open
preimages. No target-point surjectivity or whole flatness certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Topology
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.DenseGroupFlatness
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  {G H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  (f : G ⟶ H) [IsMonHom f]
  (hd : DenseRange f.left)

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
 theorem point_mulRight (p q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ H) :
    p ≫ (GrpObj.mulRight q).hom = p*q := by
  simp only [GrpObj.mulRight_hom, comp_lift_assoc, Category.comp_id,
    comp_toUnit_assoc, toUnit_unit, Category.id_comp, Hom.mul_def]

variable {U : Scheme.{u}} (j : U ⟶ H.left) [IsOpenImmersion j]
include hd in
omit [GrpObj G] [IsMonHom f] in
/-- Dense images construct source translation parameters covering each
closed target point, without a target point-lifting hypothesis. -/
theorem covers_closed [Nonempty U] (x : H.left) (hx : IsClosed ({x} : Set H.left)) :
    ∃ g u, GroupFlatOpen.translated f j g u = x := by
  let q := GroupFlatOpen.point x hx
  let β : H ≅ H := (asIso ι[H]).trans (GrpObj.mulRight q)
  let j' : U ⟶ H.left := j ≫ β.hom.left
  haveI : IsOpenImmersion j' := by dsimp [j']; infer_instance
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hP : IsOpen (Set.range j') := j'.isOpenEmbedding.isOpen_range
  obtain ⟨z,hz⟩ := hd.exists_mem_open hP ⟨j' u₀,u₀,rfl⟩
  let P : Set G.left := f.left ⁻¹' Set.range j'
  have hPo : IsOpen P := hP.preimage f.left.continuous
  letI : JacobsonSpace G.left := @LocallyOfFiniteType.jacobsonSpace G.left (Spec (.of K))
    G.hom inferInstance inferInstance
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints (Z := P) ⟨z,hz⟩ hPo.isLocallyClosed
  obtain ⟨u,hu⟩ := hz
  let g := GroupFlatOpen.point z hzc
  let a := g ≫ f
  let p := a ≫ β.inv
  have hpβ : p⁻¹*q = a := by
    have he : p ≫ β.hom = p⁻¹*q := by
      change (p ≫ ι[H]) ≫ (GrpObj.mulRight q).hom = _
      rw [show p ≫ ι[H] = p⁻¹ from rfl, point_mulRight]
    rw [← he]
    dsimp only [p]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hp : p.left (IsLocalRing.closedPoint K) = j u := by
    apply β.hom.left.homeomorph.injective
    have he : p ≫ β.hom = a := by dsimp only [p]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hv := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) he
    change β.hom.left (p.left (IsLocalRing.closedPoint K)) = f.left (g.left (IsLocalRing.closedPoint K)) at hv
    have hgv : g.left (IsLocalRing.closedPoint K) = z :=
      GroupFlatOpen.point_value (K := K) (H := G) z hzc
    rw [hgv] at hv
    exact hv.trans hu.symm
  have hq : p ≫ (GrpObj.mulRight a).hom = q := by
    rw [point_mulRight, ← hpβ, mul_inv_cancel_left]
  have hv := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) hq
  change (GrpObj.mulRight a).hom.left (p.left (IsLocalRing.closedPoint K)) =
    (GroupFlatOpen.point x hx).left (IsLocalRing.closedPoint K) at hv
  rw [hp,GroupFlatOpen.point_value] at hv
  exact ⟨g,u,hv⟩

include hd in
omit [GrpObj G] [IsMonHom f] in
/-- Closed-complement detection upgrades the translated opens to all
scheme points; source translations still have true source-TARGET squares. -/
theorem covers [Nonempty U] (x : H.left) : ∃ g u, GroupFlatOpen.translated f j g u = x := by
  letI : JacobsonSpace H.left := @LocallyOfFiniteType.jacobsonSpace H.left (Spec (.of K))
    H.hom inferInstance inferInstance
  letI : ∀ g, IsOpenImmersion (GroupFlatOpen.translated f j g) := GroupFlatOpen.translated_open f j
  let V : H.left.Opens := ⨆ g, (GroupFlatOpen.translated f j g).opensRange
  by_contra h
  have hx : x ∉ (V : Set H.left) := by
    simpa only [V,TopologicalSpace.Opens.coe_iSup,Set.mem_iUnion,Scheme.Hom.coe_opensRange,Set.mem_range] using h
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨x,hx⟩ V.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨g,u,hu⟩ := covers_closed f hd j y hyc
  apply hy
  change y ∈ (⨆ g, (GroupFlatOpen.translated f j g).opensRange : H.left.Opens)
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨g,u,hu⟩

include hd in
/-- Density, group diagrams and one full-preimage flat open prove
whole Flat. The public affine application constructs that open internally. -/
theorem flat_of_open [Nonempty U] [Flat (pullback.fst j f.left)] : Flat f.left := by
  letI : ∀ g, IsOpenImmersion (GroupFlatOpen.translated f j g) := GroupFlatOpen.translated_open f j
  let C : H.left.OpenCover := Scheme.Cover.mkOfCovers
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) (fun _ => U) (GroupFlatOpen.translated f j)
    (covers f hd j) (fun _ => inferInstance)
  letI : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := RingHom.Flat)
  apply IsZariskiLocalAtTarget.of_openCover (P := @Flat.{u}) C
  intro g
  change Flat (pullback.snd f.left (GroupFlatOpen.translated f j g))
  letI := GroupFlatOpen.translated_flat f j g
  rw [← pullbackSymmetry_hom_comp_fst]
  infer_instance

include hd in
/-- Genuine reduced affine finite-type GROUP targets the required flat
open. No flatness or point-surjectivity certificate is received. -/
theorem flat [IsAffine G.left] [IsAffine H.left] [IsReduced H.left] : Flat f.left := by
  obtain ⟨V,hV,hF⟩ := AffineGroupFlatNeighborhood.nonempty_flat_open f
  letI : Nonempty V := nonempty_subtype.mpr hV
  letI := hF
  exact flat_of_open f hd V.ι

include hd in
/-- The flat, finitely presented map is open. Its image has source
preimages, and dense source translations cover every target scheme point. -/
theorem surjective [IsAffine G.left] [IsAffine H.left] [IsReduced H.left] : Surjective f.left := by
  letI := flat f hd
  letI := AffineGroupFlatNeighborhood.map_finitePresentation f
  let U : H.left.Opens := ⟨Set.range f.left, by simpa only [Set.image_univ] using f.left.isOpenMap _ isOpen_univ⟩
  letI : Nonempty U := ⟨⟨f.left ((η[G]).left (IsLocalRing.closedPoint K)), _, rfl⟩⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨g,u,hu⟩ := covers f hd U.ι x
  obtain ⟨z,hz⟩ := u.property
  refine ⟨(GrpObj.mulRight g).hom.left z, ?_⟩
  have hs := congrArg (fun a => a.left z) (AffineFieldFlat.translation_square f g)
  change f.left ((GrpObj.mulRight g).hom.left z) =
    (GrpObj.mulRight (g ≫ f)).hom.left (f.left z) at hs
  rw [hz] at hs
  exact hs.trans hu
end LocalDensityMass.DenseGroupFlatness

namespace LocalDensityMass.FieldPullbackSurjectivity
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} (f : G ⟶ H)
  (K : Type u) [Field K] [Algebra k K]
/-- True cartesian field projections reflect scheme surjectivity. -/
theorem reflects
    (hf : Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left) :
    Surjective f.left := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  letI : Subsingleton (Spec (CommRingCat.of k)) := inferInstance
  letI : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  let T := Over.pullback b
  letI : Surjective (T.map f).left := hf
  have he : (T.map f).left ≫ pullback.fst H.hom b = pullback.fst G.hom b ≫ f.left := by
    change ((Over.pullback b).map f).left ≫ pullback.fst H.hom b =
      pullback.fst G.hom b ≫ f.left
    exact pullback.lift_fst _ _ _
  haveI : Surjective (pullback.fst H.hom b) := inferInstance
  have hc : Surjective (pullback.fst G.hom b ≫ f.left) := by
    rw [← he]
    infer_instance
  exact ⟨Function.Surjective.of_comp hc.1⟩
end LocalDensityMass.FieldPullbackSurjectivity
