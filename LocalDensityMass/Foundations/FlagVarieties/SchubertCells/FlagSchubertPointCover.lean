import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertFieldCover

/-! All-point cell cover through finite constructible Jacobson detection.
Whole successive-stratum ideals and arbitrary-Scheme single labels remain separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.ConstructibleImage
variable {Y : Type*} [TopologicalSpace Y] [JacobsonSpace Y]

/-- Constructible subsets are determined by their closed points, not merely by their closures. -/
theorem eq_of_closed (S T : Set Y) (hS : IsConstructible S) (hT : IsConstructible T)
    (h : ∀ y, IsClosed ({y} : Set Y) → (y ∈ S ↔ y ∈ T)) : S = T := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hn
    obtain ⟨z,hz,hzc⟩ := exists_closed (S \ T) (hS.sdiff hT) ⟨y,hy,hn⟩
    exact hz.2 ((h z hzc).mp hz.1)
  · intro y hy
    by_contra hn
    obtain ⟨z,hz,hzc⟩ := exists_closed (T \ S) (hT.sdiff hS) ⟨y,hy,hn⟩
    exact hz.2 ((h z hzc).mpr hz.1)

/-- A finite constructible closed-point cover covers all points, including generic points. -/
theorem finite_cover {ι : Type*} [Finite ι] (S : ι → Set Y)
    (hc : ∀ i, IsConstructible (S i))
    (h : ∀ y, IsClosed ({y} : Set Y) → ∃ i, y ∈ S i) : (⋃ i, S i) = Set.univ := by
  apply eq_of_closed _ _ (IsConstructible.iUnion hc) IsConstructible.univ
  intro y hy
  exact ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_iUnion.mpr (h y hy)⟩
end LocalDensityMass.ConstructibleImage

namespace LocalDensityMass.ClosedPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  {X Y : Over (NaiveOrthogonal.Base (A := K))}
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]

/-- An immersion-image rational point has a unique whole lift.
Finite-type closed-point classification is used on both schemes. -/
theorem immersion_point_lift (f : X ⟶ Y) [IsImmersion f.left]
    (p : NaiveOrthogonal.affineTest (A := K) K ⟶ Y)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ Set.range f.left) :
    ∃! q : NaiveOrthogonal.affineTest (A := K) K ⟶ X, q ≫ f = p := by
  let i : NaiveOrthogonal.affineTest (A := K) K ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) :=
    ConnectedOpenGroupImage.baseIso (k := K)
  let p0 := i.inv ≫ p
  have hp0 : p0.left (IsLocalRing.closedPoint K) ∈ Set.range f.left := hp
  obtain ⟨z,hz⟩ := hp0
  have hc : IsClosed ({p0.left (IsLocalRing.closedPoint K)} : Set Y.left) :=
    (overEquiv Y p0).property
  have hzclosed : IsClosed ({z} : Set X.left) := by
    have he : f.left ⁻¹' ({p0.left (IsLocalRing.closedPoint K)} : Set Y.left) = {z} := by
      rw [← hz,← Set.image_singleton,Set.preimage_image_eq _ f.left.isEmbedding.injective]
    exact he ▸ hc.preimage f.left.continuous
  let q0 := (overEquiv X).symm ⟨z,hzclosed⟩
  have hv : q0.left (IsLocalRing.closedPoint K) = z :=
    congrArg Subtype.val ((overEquiv X).apply_symm_apply ⟨z,hzclosed⟩)
  have he : q0 ≫ f = p0 := by
    apply (overEquiv Y).injective
    apply Subtype.ext
    change f.left (q0.left (IsLocalRing.closedPoint K)) = p0.left (IsLocalRing.closedPoint K)
    rw [hv,hz]
  have hq : (i.hom ≫ q0) ≫ f = p := by
    rw [Category.assoc,he]
    exact i.hom_inv_id_assoc p
  have : Mono f := Over.mono_of_mono_left _
  exact ⟨_,hq,fun q h => (cancel_mono f).mp (h.trans hq.symm)⟩
end LocalDensityMass.ClosedPoints

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertPrefix
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "bs" => (fun t : Fin s.length => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
local notation "P" => L.quotientFieldFlagRationalSubspace D m hm K s bs

local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K


/-- The cell is locally of finite type over same K, internally from its immersion. -/
theorem quotientFieldSchubertCell_locallyFiniteType (w : Equiv.Perm (Fin N)) :
    LocallyOfFiniteType (L.quotientFieldSchubertCellObject D m hm K e w s).hom := by
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  rw [← Over.w (L.quotientFieldSchubertCellInclusion D m hm K e w s)]
  infer_instance

/-- The underlying image of EACH cell is constructible in same Z. -/
theorem quotientFieldSchubertCell_image_constructible (w : Equiv.Perm (Fin N)) :
    IsConstructible (Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left) := by
  have := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  have hl := (L.quotientFieldSchubertCellInclusion D m hm K e w s).left.isLocallyClosed_range
  have hC : IsConstructible (closure (Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left)) := by
    simpa only [compl_compl] using ((NoetherianSpace.isCompact _).isConstructible
      (isClosed_closure (s := Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left)).isOpen_compl).compl
  rw [← coborder_inter_closure (s := Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left)]
  exact ((NoetherianSpace.isCompact _).isConstructible hl.isOpen_coborder).inter hC

/-- Closed points of same Z lie in cells, through canonical field maps. -/
theorem quotientFieldSchubertCell_closed_cover
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : (L.quotientFieldFiniteFlagSpace D m hm K s).left)
    (hx : IsClosed ({x} : Set (L.quotientFieldFiniteFlagSpace D m hm K s).left)) :
    ∃ w : Equiv.Perm (Fin N), x ∈ Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left := by
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  let i : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  let q := (ClosedPoints.overEquiv (L.quotientFieldFiniteFlagSpace D m hm K s)).symm ⟨x,hx⟩
  let p := i.hom ≫ q
  have hv : p.left (IsLocalRing.closedPoint K) = x := congrArg Subtype.val
    ((ClosedPoints.overEquiv (L.quotientFieldFiniteFlagSpace D m hm K s)).apply_symm_apply ⟨x,hx⟩)
  obtain ⟨w,⟨z,hz,_⟩,_⟩ := L.quotientFieldSchubertCell_field_cover D m hm K e s hs hc p
  exact ⟨w,z.left (IsLocalRing.closedPoint K),
    (congrArg (fun f => f.left (IsLocalRing.closedPoint K)) hz).trans hv⟩

/-- All underlying points, including nonclosed and generic points, are covered by the cells. -/
theorem quotientFieldSchubertCell_image_cover
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1) :
    (⋃ w : Equiv.Perm (Fin N), Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left) = Set.univ := by
  have := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  exact ConstructibleImage.finite_cover _
    (fun w => L.quotientFieldSchubertCell_image_constructible D m hm K e s w)
    (fun x hx => L.quotientFieldSchubertCell_closed_cover D m hm K e s hs hc x hx)

/-- Distinct labels have disjoint entire cell images, not only disjoint rational images. -/
theorem quotientFieldSchubertCell_images_disjoint
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (w v : Equiv.Perm (Fin N)) (hwv : w ≠ v) :
    Disjoint (Set.range (L.quotientFieldSchubertCellInclusion D m hm K e w s).left)
      (Set.range (L.quotientFieldSchubertCellInclusion D m hm K e v s).left) := by
  have := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e v s
  have := L.quotientFieldSchubertCell_locallyFiniteType D m hm K e s w
  have := L.quotientFieldSchubertCell_locallyFiniteType D m hm K e s v
  apply Set.disjoint_left.mpr
  intro x hx hv
  obtain ⟨y,hy,hyc⟩ := ConstructibleImage.exists_closed _
    ((L.quotientFieldSchubertCell_image_constructible D m hm K e s w).inter
      (L.quotientFieldSchubertCell_image_constructible D m hm K e s v)) ⟨x,hx,hv⟩
  let i : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  let p := i.hom ≫ (ClosedPoints.overEquiv
    (L.quotientFieldFiniteFlagSpace D m hm K s)).symm ⟨y,hyc⟩
  have hp : p.left (IsLocalRing.closedPoint K) = y := congrArg Subtype.val
    ((ClosedPoints.overEquiv (L.quotientFieldFiniteFlagSpace D m hm K s)).apply_symm_apply ⟨y,hyc⟩)
  obtain ⟨f,hf,_⟩ := ClosedPoints.immersion_point_lift
    (L.quotientFieldSchubertCellInclusion D m hm K e w s) p (hp ▸ hy.1)
  obtain ⟨g,hg,_⟩ := ClosedPoints.immersion_point_lift
    (L.quotientFieldSchubertCellInclusion D m hm K e v s) p (hp ▸ hy.2)
  exact hwv (L.quotientFieldSchubertCell_field_label_unique D m hm K e w s hs hc v f g (hf.trans hg.symm))

/-- Every underlying point has EXACTLY ONE cell label and EXACTLY ONE underlying lift. -/
theorem quotientFieldSchubertCell_point_partition
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    ∃! w : Equiv.Perm (Fin N), ∃! z : (L.quotientFieldSchubertCellObject D m hm K e w s).left,
      (L.quotientFieldSchubertCellInclusion D m hm K e w s).left z = x := by
  have hmem : x ∈ ⋃ w : Equiv.Perm (Fin N), Set.range
      (L.quotientFieldSchubertCellInclusion D m hm K e w s).left := by
    rw [L.quotientFieldSchubertCell_image_cover D m hm K e s hs hc]
    exact Set.mem_univ _
  obtain ⟨w,z,hz⟩ := Set.mem_iUnion.mp hmem
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  refine ⟨w,⟨z,hz,fun y hy => (L.quotientFieldSchubertCellInclusion D m hm K e w s).left.isEmbedding.injective
    (hy.trans hz.symm)⟩,?_⟩
  rintro v ⟨y,hy,_⟩
  by_contra hn
  exact Set.disjoint_left.mp (L.quotientFieldSchubertCell_images_disjoint D m hm K e s hs hc v w hn)
    (show x ∈ Set.range (L.quotientFieldSchubertCellInclusion D m hm K e v s).left from ⟨y,hy⟩) ⟨z,hz⟩

/-- The inversion-coordinate flag maps partition all underlying points with unique labels and lifts. -/
theorem quotientFieldSchubertInversionFlag_point_partition
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    ∃! w : Equiv.Perm (Fin N), ∃! z :
      (AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K)).left,
      (L.quotientFieldSchubertInversionFlag D m hm K e w s hs).left z = x := by
  obtain ⟨w,⟨z,hz,_⟩,hw⟩ := L.quotientFieldSchubertCell_point_partition D m hm K e s hs hc x
  let i := L.quotientFieldSchubertCellIso D m hm K e w s hs hc
  have hy : (L.quotientFieldSchubertInversionFlag D m hm K e w s hs).left (i.hom.left z) = x :=
    (congrArg (fun f => f.left z)
      (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).2).trans hz
  have := L.quotientFieldSchubertInversionFlag_immersion D m hm K e w s hs hc
  refine ⟨w,⟨i.hom.left z,hy,fun y h =>
    (L.quotientFieldSchubertInversionFlag D m hm K e w s hs).left.isEmbedding.injective (h.trans hy.symm)⟩,?_⟩
  rintro v ⟨y,hy,_⟩
  apply hw v
  let j := L.quotientFieldSchubertCellIso D m hm K e v s hs hc
  have hzv : (L.quotientFieldSchubertCellInclusion D m hm K e v s).left (j.inv.left y) = x :=
    (congrArg (fun f => f.left y)
      (L.quotientFieldSchubertCellIso_triangles D m hm K e v s hs hc).1).trans hy
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e v s
  exact ⟨j.inv.left y,hzv,fun z h =>
    (L.quotientFieldSchubertCellInclusion D m hm K e v s).left.isEmbedding.injective (h.trans hzv.symm)⟩

/-- Same chosen Borel supplies reference basis, order and completeness internally for all-point partition. -/
theorem quotientFieldBorelSchubertCell_point_partition :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ x : (L.quotientFieldFiniteFlagSpace D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K)).left,
        ∃! w : Equiv.Perm (Fin N), ∃! z : (L.quotientFieldSchubertCellObject D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K)).left,
          (L.quotientFieldSchubertCellInclusion D m hm K e w
            (L.quotientFieldBorelChevalleyFlag D m hm K)).left z = x := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,fun x => L.quotientFieldSchubertCell_point_partition D m hm K e _ hs hc x⟩
end LocalDensityMass.BasedLattice
