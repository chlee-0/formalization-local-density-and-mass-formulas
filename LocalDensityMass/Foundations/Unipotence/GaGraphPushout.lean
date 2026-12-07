import LocalDensityMass.Foundations.Unipotence.ProductQuotientWittFactor
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeProductInclusion

/-! The negative graph used in Milne14.48. It is constructed as a
whole unit fibre, with all-scheme equations. No quotient existence is assumed
or asserted by the graph construction. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaGraphPushout
universe u
attribute [local instance] Over.cartesianMonoidalCategory
section Generic
variable {k : Type u} [CommRing k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj G]
  (n : N ⟶ G) (φ : N ⟶ AdditiveGroupScheme.object k)

/-- Commutativity comes from the additive coordinate on every scheme. -/
theorem point_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (a b : X ⟶ AdditiveGroupScheme.object k) : a*b = b*a := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  rw [AdditiveGroupScheme.schemePoints_mul,AdditiveGroupScheme.schemePoints_mul,add_comm]

/-- The sign is literal inverse, over arbitrary characteristic. -/
def graph : N ⟶ G ⊗ AdditiveGroupScheme.object k := lift n φ⁻¹

theorem graph_fst : graph n φ ≫ fst _ _ = n := lift_fst _ _
theorem graph_snd : graph n φ ≫ snd _ _ = φ⁻¹ := lift_snd _ _

theorem graph_points {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ N) :
    p ≫ graph n φ = lift (p ≫ n) (p ≫ φ)⁻¹ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,graph_fst,lift_fst]
  · simp only [Category.assoc,graph_snd,lift_snd,GrpObj.comp_inv]

theorem graph_isMonHom [IsMonHom n] [IsMonHom φ] : IsMonHom (graph n φ) := by
  have h1 (X) : (1 : X ⟶ N) ≫ graph n φ = 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc,graph_fst,MonObj.one_comp]
    · simp [Category.assoc,graph_snd,GrpObj.comp_inv,MonObj.one_comp]
  have hm (X) (a b : X ⟶ N) :
      (a*b) ≫ graph n φ = (a ≫ graph n φ)*(b ≫ graph n φ) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,graph_fst,MonObj.mul_comp]
    · simp only [Category.assoc,graph_snd,MonObj.mul_comp,GrpObj.comp_inv,mul_inv_rev]
      exact point_comm X _ _
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact h1 _
  · rw [MonObj.mul_eq_mul,hm,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

theorem graph_mono [Mono n] : Mono (graph n φ) := by
  constructor
  intro X a b h
  apply (cancel_mono n).mp
  have he := congrArg (fun t => t ≫ fst G (AdditiveGroupScheme.object k)) h
  simpa only [Category.assoc,graph_fst] using he

/-- Entire product decomposition retains the negative character. -/
theorem graph_decomposition : graph n φ =
    (n ≫ ProductQuotientWittFactor.left) * (φ ≫ ProductQuotientWittFactor.right (G := G))⁻¹ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [graph_fst,MonObj.mul_comp,GrpObj.inv_comp,ProductQuotientWittFactor.left,
      ProductQuotientWittFactor.right,MonObj.comp_one]
  · simp [graph_snd,MonObj.mul_comp,GrpObj.inv_comp,ProductQuotientWittFactor.left,
      ProductQuotientWittFactor.right,MonObj.comp_one]

/-- Commutativity of G and the Ga coordinate make the entire product commute. -/
theorem product_point_comm [IsCommMonObj G]
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (a b : X ⟶ G ⊗ AdditiveGroupScheme.object k) : a*b = b*a := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [MonObj.mul_comp]
    exact mul_comm _ _
  · simp only [MonObj.mul_comp]
    exact point_comm X _ _

/-- The graph is central after every test pullback, without reduced N. -/
theorem graph_universallyCentral [IsCommMonObj G]
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ N)
    (Y : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X)
    (q : Y ⟶ G ⊗ AdditiveGroupScheme.object k) :
    Commute (f ≫ p ≫ graph n φ) q := product_point_comm Y _ _

variable {Y : Over (NaiveOrthogonal.Base (A := k))} [GrpObj Y]
  (q : G ⊗ AdditiveGroupScheme.object k ⟶ Y) [IsMonHom q]

/-- Killing the graph is exactly the commuting character square.
No quotient/pushout universal property or point-surjectivity certificate. -/
theorem annihilate_iff : graph n φ ≫ q = 1 ↔
    n ≫ ProductQuotientWittFactor.left ≫ q =
      φ ≫ ProductQuotientWittFactor.right (G := G) ≫ q := by
  rw [graph_decomposition,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,Category.assoc]
  exact mul_inv_eq_one

/-- The graph map to the product N x Ga is the whole unit fibre of this map. -/
def sumMap : N ⊗ AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k :=
  (fst _ _ ≫ φ) * snd _ _

theorem baseGraph_sum : graph (𝟙 N) φ ≫ sumMap φ = 1 := by
  rw [sumMap,MonObj.comp_mul,← Category.assoc,graph_fst,Category.id_comp,graph_snd,mul_inv_cancel]

/-- The universal property uses every scheme test, including nilpotents. -/
theorem baseGraph_isPullback : IsPullback (graph (𝟙 N) φ) (toUnit N) (sumMap φ)
    η[AdditiveGroupScheme.object k] := by
  have hw : graph (𝟙 N) φ ≫ sumMap φ = toUnit N ≫ η[AdditiveGroupScheme.object k] := by
    rw [baseGraph_sum,Hom.one_def]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw (fun t => t.fst ≫ fst _ _) ?_ ?_ ?_)
  · intro t
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,graph_fst,Category.comp_id]
    · simp only [Category.assoc,graph_snd,GrpObj.comp_inv]
      have h : (t.fst ≫ fst N (AdditiveGroupScheme.object k) ≫ φ) *
          (t.fst ≫ snd N (AdditiveGroupScheme.object k)) = 1 := by
        have ht : t.snd = toUnit t.pt := Subsingleton.elim _ _
        have hc := t.condition
        rw [ht] at hc
        simpa only [sumMap,MonObj.comp_mul,Category.assoc,Hom.one_def] using hc
      calc
        (t.fst ≫ fst N (AdditiveGroupScheme.object k) ≫ φ)⁻¹ =
            (t.fst ≫ fst N (AdditiveGroupScheme.object k) ≫ φ)⁻¹ *
              ((t.fst ≫ fst N (AdditiveGroupScheme.object k) ≫ φ) *
                (t.fst ≫ snd N (AdditiveGroupScheme.object k))) := by rw [h,mul_one]
        _ = t.fst ≫ snd N (AdditiveGroupScheme.object k) := inv_mul_cancel_left _ _
  · intro t
    exact Subsingleton.elim _ _
  · intro t m hm ht
    have h := congrArg (fun z => z ≫ fst N (AdditiveGroupScheme.object k)) hm
    simpa only [Category.assoc,graph_fst,Category.comp_id] using h

end Generic
section Closed
variable {k : Type u} [Field k]
local instance ownFieldGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj G]
  (n : N ⟶ G) (φ : N ⟶ AdditiveGroupScheme.object k)
/-- The whole base graph is closed, without reducedness of N or its tests. -/
theorem baseGraph_closed : IsClosedImmersion (graph (𝟙 N) φ).left := by
  letI : Subsingleton (NaiveOrthogonal.Base (A := k)) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have hu : IsClosedImmersion η[AdditiveGroupScheme.object k].left :=
    isClosedImmersion_of_comp_eq_id (AdditiveGroupScheme.object k).hom
      η[AdditiveGroupScheme.object k].left η[AdditiveGroupScheme.object k].w
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((baseGraph_isPullback φ).map (Over.forget _)).flip hu

/-- Closed n gives a closed negative graph inside the same G x Ga. -/
theorem graph_closed [IsClosedImmersion n.left] : IsClosedImmersion (graph n φ).left := by
  have he : graph n φ = graph (𝟙 N) φ ≫ (n ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [graph_fst,Category.assoc,tensorHom_fst,← Category.assoc,graph_fst,Category.id_comp]
    · rw [graph_snd,Category.assoc,tensorHom_snd,Category.comp_id,graph_snd]
  letI := baseGraph_closed φ
  letI : IsClosedImmersion (n ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left :=
    FiniteSchemeProductInclusion.tensor_property (@IsClosedImmersion) n (𝟙 _) inferInstance inferInstance
  rw [he]
  change IsClosedImmersion ((graph (𝟙 N) φ).left ≫ (n ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left)
  infer_instance
end Closed
end LocalDensityMass.GaGraphPushout
