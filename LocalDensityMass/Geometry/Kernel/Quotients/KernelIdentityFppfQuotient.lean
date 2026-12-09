import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityOrbitKernel
import LocalDensityMass.Foundations.FlatDescent.InvariantAffineDescent

/-! Same-pi U0 kernel-pair isomorphism and fppf-local lifts.
The quotient formulation retains both projections and every scheme test. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance quotientGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance quotientNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance quotientQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance quotientPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm
local instance quotientKGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  L.identityRightInvariantKernelGroup D m hm

/-- Whole fibre product of same pi with itself. -/
def u0QuotientKernelPair := pullback
  (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantProjection D m hm)

/-- U0 yields the right-translation kernel-pair isomorphism. -/
def u0QuotientKernelPairIso :
    L.identityKernelObject D m ⊗ L.reducedKernelIdentityObject D m hm ≅
      L.u0QuotientKernelPair D m hm :=
  tensorIso (Iso.refl _) (L.u0InvariantKernelIso D m hm) ≪≫
    GroupKernelPair.iso (L.identityRightInvariantProjection D m hm)

/-- The first projection is literally the first factor. -/
theorem u0QuotientKernelPairIso_fst :
    (L.u0QuotientKernelPairIso D m hm).hom ≫ pullback.fst
      (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantProjection D m hm) =
        fst _ _ := by
  let e := tensorIso (Iso.refl (L.identityKernelObject D m)) (L.u0InvariantKernelIso D m hm)
  let q := L.identityRightInvariantProjection D m hm
  change (e.hom ≫ GroupKernelPair.toPair q) ≫ pullback.fst q q = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => e.hom ≫ z) (GroupKernelPair.toPair_fst q)).trans
      ((tensorHom_fst (Iso.refl (L.identityKernelObject D m)).hom
        (L.u0InvariantKernelIso D m hm).hom).trans (Category.comp_id _)))


/-- The second projection is the right U0 action. -/
theorem u0QuotientKernelPairIso_snd :
    (L.u0QuotientKernelPairIso D m hm).hom ≫ pullback.snd
      (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantProjection D m hm) =
        L.identityRightAction D m hm := by
  let e := tensorIso (Iso.refl (L.identityKernelObject D m)) (L.u0InvariantKernelIso D m hm)
  let q := L.identityRightInvariantProjection D m hm
  let i := L.identityRightInvariantKernelInclusion D m hm
  have hf : e.hom ≫ fst _ _ = fst _ _ :=
    (tensorHom_fst (Iso.refl (L.identityKernelObject D m)).hom
      (L.u0InvariantKernelIso D m hm).hom).trans (Category.comp_id _)
  have hs : (e.hom ≫ snd _ _) ≫ i =
      snd _ _ ≫ L.reducedKernelIdentityToIdentity D m hm := by
    exact (congrArg (fun z => z ≫ i)
      (tensorHom_snd (Iso.refl (L.identityKernelObject D m)).hom
        (L.u0InvariantKernelIso D m hm).hom)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun z => snd _ _ ≫ z)
          (L.reducedKernelIdentityToInvariantKernel_triangle D m hm)))
  have ht : GroupKernelPair.toPair q ≫ pullback.snd q q =
      fst (L.identityKernelObject D m) (L.identityRightInvariantKernelObject D m hm) *
        (snd (L.identityKernelObject D m) (L.identityRightInvariantKernelObject D m hm) ≫ i) :=
    GroupKernelPair.toPair_snd q
  change (e.hom ≫ GroupKernelPair.toPair q) ≫ pullback.snd q q = _
  calc
    _ = e.hom ≫ (fst _ _ * (snd _ _ ≫ i)) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun z => e.hom ≫ z) ht)
    _ = (e.hom ≫ fst _ _) * ((e.hom ≫ snd _ _) ≫ i) :=
      (MonObj.comp_mul _ _ _).trans
        (congrArg (fun z => (e.hom ≫ fst _ _) * z) (Category.assoc _ _ _).symm)
    _ = fst _ _ * (snd _ _ ≫ L.reducedKernelIdentityToIdentity D m hm) :=
      congrArg₂ (fun a b => a * b) hf hs
    _ = L.identityRightAction D m hm := rfl


/-- The right-action square is the categorical pullback. -/
theorem u0Quotient_isPullback :
    IsPullback (fst (L.identityKernelObject D m) (L.reducedKernelIdentityObject D m hm))
      (L.identityRightAction D m hm)
      (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantProjection D m hm) :=
  IsPullback.of_iso_pullback ⟨(L.identityRightInvariantProjection_invariant D m hm).symm⟩
    (L.u0QuotientKernelPairIso D m hm)
    (L.u0QuotientKernelPairIso_fst D m hm) (L.u0QuotientKernelPairIso_snd D m hm)

/-- Both underlying scheme projections form the same pullback. -/
theorem u0Quotient_scheme_isPullback :
    IsPullback (fst (L.identityKernelObject D m) (L.reducedKernelIdentityObject D m hm)).left
      (L.identityRightAction D m hm).left
      (L.identityRightInvariantProjection D m hm).left (L.identityRightInvariantProjection D m hm).left :=
  (L.u0Quotient_isPullback D m hm).map (Over.forget _)

/-- Equal pi values have a UNIQUE right-U0 difference on every scheme. -/
theorem u0Quotient_unique_difference
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p q : X ⟶ L.identityKernelObject D m)
    (h : p ≫ L.identityRightInvariantProjection D m hm =
      q ≫ L.identityRightInvariantProjection D m hm) :
    ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
      p * (u ≫ L.reducedKernelIdentityToIdentity D m hm) = q := by
  have hd : (p⁻¹*q) ≫ L.identityRightInvariantProjection D m hm = 1 := by
    change GroupSchemeKernel.pointHom (L.identityRightInvariantProjection D m hm) X (p⁻¹*q) = 1
    rw [map_mul,map_inv]
    change (p ≫ L.identityRightInvariantProjection D m hm)⁻¹ *
      (q ≫ L.identityRightInvariantProjection D m hm) = 1
    rw [h,inv_mul_cancel]
  obtain ⟨u,hu,uniq⟩ := L.identityRightInvariantKernel_unique_u0_lift D m hm X (p⁻¹*q) hd
  refine ⟨u,?_,?_⟩
  · change p * (u ≫ L.reducedKernelIdentityToIdentity D m hm) = q
    rw [hu,mul_inv_cancel_left]
  · intro v hv
    exact uniq v ((eq_inv_mul_iff_mul_eq).mpr hv)

/-- Exact right-U0 orbit relation on every scheme test. -/
theorem u0Quotient_equal_iff
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p q : X ⟶ L.identityKernelObject D m) :
    p ≫ L.identityRightInvariantProjection D m hm = q ≫ L.identityRightInvariantProjection D m hm ↔
      ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
        p * (u ≫ L.reducedKernelIdentityToIdentity D m hm) = q := by
  constructor
  · exact L.u0Quotient_unique_difference D m hm X p q
  · rintro ⟨u,hu,_⟩
    have hn : L.reducedKernelIdentityToIdentity D m hm ≫
        L.identityRightInvariantProjection D m hm = 1 := by
      rw [L.identityRightInvariantProjection_subgroup_unit,MonObj.one_comp]
    rw [← hu,MonObj.mul_comp,Category.assoc,hn,MonObj.comp_one,mul_one]

/-- The right-U0 orbit relation is the pi-fibre relation,
by the proved unique-difference theorem, including nonreduced tests. -/
def u0QuotientOrbitSetoid (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Setoid (X ⟶ L.identityKernelObject D m) :=
  Setoid.ker (fun p => p ≫ L.identityRightInvariantProjection D m hm)

theorem u0QuotientOrbitSetoid_iff
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p q : X ⟶ L.identityKernelObject D m) :
    (L.u0QuotientOrbitSetoid D m hm X).r p q ↔
      ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
        p * (u ≫ L.reducedKernelIdentityToIdentity D m hm) = q :=
  L.u0Quotient_equal_iff D m hm X p q

/-- Orbit classes map to the same quotient scheme points. -/
def u0QuotientOrbitMap (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Quotient (L.u0QuotientOrbitSetoid D m hm X) →
      (X ⟶ L.identityRightInvariantObject D m hm) :=
  Quotient.lift (fun p => p ≫ L.identityRightInvariantProjection D m hm) (fun _ _ h => h)

theorem u0QuotientOrbitMap_injective (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (L.u0QuotientOrbitMap D m hm X) := by
  intro a b
  induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
      intro h
      exact Quotient.sound h

/-- All orbit classes retain pullback along ANY scheme map. -/
def u0QuotientOrbitPullback {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y) :
    Quotient (L.u0QuotientOrbitSetoid D m hm Y) →
      Quotient (L.u0QuotientOrbitSetoid D m hm X) :=
  Quotient.map (fun p => f ≫ p) (by
    intro p q h
    change (f ≫ p) ≫ L.identityRightInvariantProjection D m hm =
      (f ≫ q) ≫ L.identityRightInvariantProjection D m hm
    change p ≫ L.identityRightInvariantProjection D m hm =
      q ≫ L.identityRightInvariantProjection D m hm at h
    rw [Category.assoc,Category.assoc,h])

theorem u0QuotientOrbitMap_natural {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (c : Quotient (L.u0QuotientOrbitSetoid D m hm Y)) :
    L.u0QuotientOrbitMap D m hm X (L.u0QuotientOrbitPullback D m hm f c) =
      f ≫ L.u0QuotientOrbitMap D m hm Y c := by
  induction c using Quotient.inductionOn with | h p => exact Category.assoc _ _ _

/-- Orbit-class presheaf, including both pullback coherence laws. -/
def u0QuotientOrbitPresheaf : (Over (NaiveOrthogonal.Base (A := κ)))ᵒᵖ ⥤ Type u where
  obj X := Quotient (L.u0QuotientOrbitSetoid D m hm X.unop)
  map f := TypeCat.ofHom (L.u0QuotientOrbitPullback D m hm f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro c
    induction c using Quotient.inductionOn with | h p =>
      change Quotient.mk _ (𝟙 X.unop ≫ p) = Quotient.mk _ p
      rw [Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    induction c using Quotient.inductionOn with | h p =>
      change Quotient.mk _ ((g.unop ≫ f.unop) ≫ p) = Quotient.mk _ (g.unop ≫ f.unop ≫ p)
      rw [Category.assoc]

/-- The natural orbit-class map to the represented same Spec(B). -/
def u0QuotientOrbitComparison : L.u0QuotientOrbitPresheaf D m hm ⟶
    yoneda.obj (L.identityRightInvariantObject D m hm) where
  app X := TypeCat.ofHom (L.u0QuotientOrbitMap D m hm X.unop)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro c
    exact L.u0QuotientOrbitMap_natural D m hm f.unop c

/-- Local lifting scheme for ANY quotient scheme point. -/
def u0QuotientCover {X : Over (NaiveOrthogonal.Base (A := κ))}
    (q : X ⟶ L.identityRightInvariantObject D m hm) :=
  GroupKernelPair.cover (L.identityRightInvariantProjection D m hm) q

def u0QuotientCoverMap {X : Over (NaiveOrthogonal.Base (A := κ))}
    (q : X ⟶ L.identityRightInvariantObject D m hm) : L.u0QuotientCover D m hm q ⟶ X :=
  GroupKernelPair.coverMap (L.identityRightInvariantProjection D m hm) q

def u0QuotientCoverLift {X : Over (NaiveOrthogonal.Base (A := κ))}
    (q : X ⟶ L.identityRightInvariantObject D m hm) :
    L.u0QuotientCover D m hm q ⟶ L.identityKernelObject D m :=
  GroupKernelPair.coverLift (L.identityRightInvariantProjection D m hm) q

/-- Whole lift triangle, without geometry hypotheses on X or Gamma(X). -/
theorem u0QuotientCover_triangle {X : Over (NaiveOrthogonal.Base (A := κ))}
    (q : X ⟶ L.identityRightInvariantObject D m hm) :
    L.u0QuotientCoverLift D m hm q ≫ L.identityRightInvariantProjection D m hm =
      L.u0QuotientCoverMap D m hm q ≫ q := GroupKernelPair.cover_triangle _ _

/-- The local cover is flat, surjective and locally finitely presented. -/
theorem u0QuotientCover_fppf {X : Over (NaiveOrthogonal.Base (A := κ))}
    (q : X ⟶ L.identityRightInvariantObject D m hm) :
    Flat (L.u0QuotientCoverMap D m hm q).left ∧
      Surjective (L.u0QuotientCoverMap D m hm q).left ∧
      LocallyOfFinitePresentation (L.u0QuotientCoverMap D m hm q).left :=
  GroupKernelPair.cover_fppf _ q
    (L.identityRightInvariantProjection_flat_surjective D m hm).1
    (L.identityRightInvariantProjection_flat_surjective D m hm).2
    (L.identityRightInvariantProjection_finitePresentation D m hm)

/-- Every target scheme point has a PROVED fppf-local lift through same pi. -/
theorem u0Quotient_local_lifts (X : Over (NaiveOrthogonal.Base (A := κ)))
    (q : X ⟶ L.identityRightInvariantObject D m hm) :
    ∃ (Y : Over (NaiveOrthogonal.Base (A := κ))) (s : Y ⟶ X)
      (g : Y ⟶ L.identityKernelObject D m),
      Flat s.left ∧ Surjective s.left ∧ LocallyOfFinitePresentation s.left ∧
        g ≫ L.identityRightInvariantProjection D m hm = s ≫ q := by
  exact ⟨L.u0QuotientCover D m hm q,L.u0QuotientCoverMap D m hm q,
    L.u0QuotientCoverLift D m hm q,(L.u0QuotientCover_fppf D m hm q).1,
    (L.u0QuotientCover_fppf D m hm q).2.1,(L.u0QuotientCover_fppf D m hm q).2.2,
    L.u0QuotientCover_triangle D m hm q⟩

/-- The natural injection from orbit classes is fppf-locally surjective.
There is no assertion of global surjectivity on arbitrary scheme tests. -/
theorem u0QuotientOrbitMap_local_surjective (X : Over (NaiveOrthogonal.Base (A := κ)))
    (q : X ⟶ L.identityRightInvariantObject D m hm) :
    ∃ (Y : Over (NaiveOrthogonal.Base (A := κ))) (s : Y ⟶ X)
      (c : Quotient (L.u0QuotientOrbitSetoid D m hm Y)),
      Flat s.left ∧ Surjective s.left ∧ LocallyOfFinitePresentation s.left ∧
        L.u0QuotientOrbitMap D m hm Y c = s ≫ q := by
  exact ⟨L.u0QuotientCover D m hm q,L.u0QuotientCoverMap D m hm q,
    Quotient.mk _ (L.u0QuotientCoverLift D m hm q),
    (L.u0QuotientCover_fppf D m hm q).1,(L.u0QuotientCover_fppf D m hm q).2.1,
    (L.u0QuotientCover_fppf D m hm q).2.2,L.u0QuotientCover_triangle D m hm q⟩

end LocalDensityMass.BasedLattice
