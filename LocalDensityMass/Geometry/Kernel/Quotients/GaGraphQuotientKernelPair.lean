import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterDifference

/-! The kernel pair of the constructed scheme map is the negative
 graph action. No bottom group law or IsMonHom q is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaGraphQuotientKernelPair
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance kernelPairGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (t : E ⟶ AdditiveGroupScheme.object k)
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) f η[H])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
  (ha : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) (a : X ⟶ N),
    (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ))

/-- Right translation by the same negative graph. -/
def action : (E ⊗ AdditiveGroupScheme.object k) ⊗ N ⟶ E ⊗ AdditiveGroupScheme.object k :=
  fst _ _ * (snd _ _ ≫ GaGraphPushout.graph n φ)

theorem action_points {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E ⊗ AdditiveGroupScheme.object k) (a : X ⟶ N) :
    lift p a ≫ action n φ = p*(a ≫ GaGraphPushout.graph n φ) := by
  rw [action,MonObj.comp_mul,← Category.assoc,lift_fst,lift_snd]

theorem action_fst : action n φ ≫ fst E (AdditiveGroupScheme.object k) =
    (fst _ _ ≫ fst _ _) * (snd _ _ ≫ n) := by
  rw [action,MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_fst]

theorem action_snd : action n φ ≫ snd E (AdditiveGroupScheme.object k) =
    (fst _ _ ≫ snd _ _) * (snd _ _ ≫ φ)⁻¹ := by
  rw [action,MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_snd,GrpObj.comp_inv]

include hk ha in
/-- Whole orbit invariance on every scheme,including nilpotents. -/
theorem orbit_invariant {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E ⊗ AdditiveGroupScheme.object k) (a : X ⟶ N) :
    (p*(a ≫ GaGraphPushout.graph n φ)) ≫ GaGraphQuotientScheme.map f t =
      p ≫ GaGraphQuotientScheme.map f t := by
  have hfst : (p*(a ≫ GaGraphPushout.graph n φ)) ≫ fst E (AdditiveGroupScheme.object k) =
      (p ≫ fst _ _)*(a ≫ n) := by
    rw [MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_fst]
  have hsnd : (p*(a ≫ GaGraphPushout.graph n φ)) ≫ snd E (AdditiveGroupScheme.object k) =
      (p ≫ snd _ _)*(a ≫ φ)⁻¹ := by
    rw [MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_snd,GrpObj.comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,GaGraphQuotientScheme.map_fst,← Category.assoc,hfst,
      MonObj.mul_comp]
    simp only [Category.assoc,KernelCharacterDifference.kernel_identity f n hk,
      MonObj.comp_one,mul_one,GaGraphQuotientScheme.map_fst]
  · rw [Category.assoc,GaGraphQuotientScheme.map_snd,MonObj.comp_mul,
      ← Category.assoc,hfst,hsnd,ha X (p ≫ fst _ _) a]
    rw [mul_assoc,← mul_assoc (a ≫ φ),GaGraphPushout.point_comm X (a ≫ φ) (p ≫ snd _ _)]
    simp only [Category.assoc,GaGraphQuotientScheme.map_snd,MonObj.comp_mul]
    group

include hk ha in
theorem action_invariant : action n φ ≫ GaGraphQuotientScheme.map f t =
    fst _ _ ≫ GaGraphQuotientScheme.map f t :=
  orbit_invariant f t n hk φ ha (fst _ _) (snd _ _)

/-- Top projections of a pair in the scheme kernel pair. -/
theorem same_top {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k)
    (h : p ≫ GaGraphQuotientScheme.map f t = q ≫ GaGraphQuotientScheme.map f t) :
    (p ≫ fst _ _) ≫ f = (q ≫ fst _ _) ≫ f := by
  have he := congrArg (fun z => z ≫ fst H (AdditiveGroupScheme.object k)) h
  simpa only [Category.assoc,GaGraphQuotientScheme.map_fst] using he

/-- Graph coordinate from the top whole kernel square. -/
def difference {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k)
    (h : p ≫ GaGraphQuotientScheme.map f t = q ≫ GaGraphQuotientScheme.map f t) : X ⟶ N :=
  KernelCharacterDifference.difference f n hk (p ≫ fst _ _) (q ≫ fst _ _) (same_top f t p q h)

include ha in
/-- Both coordinates recover the full second point from the first. -/
theorem difference_action {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k)
    (h : p ≫ GaGraphQuotientScheme.map f t = q ≫ GaGraphQuotientScheme.map f t) :
    p*(difference f t n hk p q h ≫ GaGraphPushout.graph n φ) = q := by
  have hn : difference f t n hk p q h ≫ n = (p ≫ fst _ _)⁻¹*(q ≫ fst _ _) :=
    KernelCharacterDifference.difference_inclusion _ _ _ _ _ _
  have hr : (p ≫ fst _ _)*(difference f t n hk p q h ≫ n) = q ≫ fst _ _ := by
    rw [hn,mul_inv_cancel_left]
  have ht : q ≫ fst _ _ ≫ t =
      (p ≫ fst _ _ ≫ t)*(difference f t n hk p q h ≫ φ) := by
    have he := ha X (p ≫ fst _ _) (difference f t n hk p q h)
    rw [hr] at he
    simpa only [Category.assoc] using he
  have he := congrArg (fun z => z ≫ snd H (AdditiveGroupScheme.object k)) h
  have he' : (p ≫ fst _ _ ≫ t)*(p ≫ snd _ _) =
      (q ≫ fst _ _ ≫ t)*(q ≫ snd _ _) := by
    simpa only [Category.assoc,GaGraphQuotientScheme.map_snd,MonObj.comp_mul] using he
  rw [ht,mul_assoc] at he'
  have hc := mul_left_cancel he'
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_fst,hr]
  · rw [MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_snd,GrpObj.comp_inv,hc,
      GaGraphPushout.point_comm X (difference f t n hk p q h ≫ φ) (q ≫ snd _ _)]
    exact mul_inv_cancel_right _ _

/-- No pointwise quotient certificate: uniqueness is the whole kernel UP. -/
theorem difference_unique {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k)
    (h : p ≫ GaGraphQuotientScheme.map f t = q ≫ GaGraphQuotientScheme.map f t)
    (a : X ⟶ N) (he : p*(a ≫ GaGraphPushout.graph n φ) = q) :
    a = difference f t n hk p q h := by
  apply KernelCharacterDifference.difference_unique
  have hh := congrArg (fun z => z ≫ fst E (AdditiveGroupScheme.object k)) he
  have hh' : (p ≫ fst _ _)*(a ≫ n) = q ≫ fst _ _ := by
    simpa only [MonObj.mul_comp,Category.assoc,GaGraphPushout.graph_fst] using hh
  rw [← hh',inv_mul_cancel_left]

include hk ha in
/-- Same-image pairs are exactly UNIQUE graph translates on every scheme. -/
theorem equal_image_iff {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ E ⊗ AdditiveGroupScheme.object k) :
    p ≫ GaGraphQuotientScheme.map f t = q ≫ GaGraphQuotientScheme.map f t ↔
      ∃! a : X ⟶ N, p*(a ≫ GaGraphPushout.graph n φ) = q := by
  constructor
  · intro h
    exact ⟨difference f t n hk p q h,difference_action f t n hk φ ha p q h,
      fun a he => difference_unique f t n hk φ p q h a he⟩
  · rintro ⟨a,he,_⟩
    rw [← he,orbit_invariant f t n hk φ ha]

include hk ha in
def toPair : (E ⊗ AdditiveGroupScheme.object k) ⊗ N ⟶
    pullback (GaGraphQuotientScheme.map f t) (GaGraphQuotientScheme.map f t) :=
  pullback.lift (fst _ _) (action n φ) (action_invariant f t n hk φ ha).symm

theorem toPair_fst : toPair f t n hk φ ha ≫ pullback.fst _ _ = fst _ _ := pullback.lift_fst _ _ _
theorem toPair_snd : toPair f t n hk φ ha ≫ pullback.snd _ _ = action n φ := pullback.lift_snd _ _ _

def fromPair : pullback (GaGraphQuotientScheme.map f t) (GaGraphQuotientScheme.map f t) ⟶
    (E ⊗ AdditiveGroupScheme.object k) ⊗ N :=
  lift (pullback.fst _ _) (difference f t n hk (pullback.fst _ _) (pullback.snd _ _) pullback.condition)

theorem fromPair_fst : fromPair f t n hk ≫ fst _ _ = pullback.fst _ _ := lift_fst _ _
theorem fromPair_snd : fromPair f t n hk ≫ snd _ _ =
    difference f t n hk (pullback.fst _ _) (pullback.snd _ _) pullback.condition := lift_snd _ _

include hk ha in
/-- Canonical isomorphism to the entire scheme kernel pair. -/
def canonicalIso : (E ⊗ AdditiveGroupScheme.object k) ⊗ N ≅
    pullback (GaGraphQuotientScheme.map f t) (GaGraphQuotientScheme.map f t) where
  hom := toPair f t n hk φ ha
  inv := fromPair f t n hk
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply hk.hom_ext
      · simp only [Category.id_comp,Category.assoc]
        rw [← Category.assoc (fromPair f t n hk) (snd _ _) n,fromPair_snd,difference,
          KernelCharacterDifference.difference_inclusion]
        rw [MonObj.comp_mul,GrpObj.comp_inv]
        simp only [← Category.assoc,toPair_fst,toPair_snd,action_fst]
        exact inv_mul_cancel_left
          (fst (E ⊗ AdditiveGroupScheme.object k) N ≫ fst E (AdditiveGroupScheme.object k))
          (snd (E ⊗ AdditiveGroupScheme.object k) N ≫ n)
      · exact Subsingleton.elim _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · rw [Category.assoc,toPair_snd,action,MonObj.comp_mul,fromPair_fst,
        ← Category.assoc,fromPair_snd,Category.id_comp]
      exact difference_action f t n hk φ ha _ _ _
end LocalDensityMass.GaGraphQuotientKernelPair
