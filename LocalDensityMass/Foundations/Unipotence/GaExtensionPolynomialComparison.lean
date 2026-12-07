import LocalDensityMass.Foundations.Unipotence.GaExtensionSectionComparison
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleWittPullback

/-! Extension comparison with the polynomial cocycle extension.
This comparison displays the section and whole polynomial evaluation identity;
the finite-H endpoint constructs and proves both. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaExtensionPolynomialComparison
open PolynomialCocycleHalving
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[H]) (s : H ⟶ E) (hs : s ≫ f = 𝟙 H)
  (j : H ⟶ AdditiveGroupScheme.object k) [IsMonHom j]
  (P : PairRing (R := k)) (hc : defect P = 0) (hp : swap P = P) (hl : leftZero P = 0) (hr : rightZero P = 0)
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k

/-- Underlying represented equivalence, with both groups bound internally. -/
def polyEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ PolynomialCocycleExtension.object k) ≃ PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  exact (PolynomialCocycleExtension.schemePointsMulEquiv k P hc hp hl hr X).toEquiv

theorem polyEquiv_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : X ⟶ Y)
    (p : Y ⟶ PolynomialCocycleExtension.object k) :
    polyEquiv P hc hp hl hr X (a ≫ p) =
      ⟨NaiveOrthogonal.globalPullback a (polyEquiv P hc hp hl hr Y p).first,
        NaiveOrthogonal.globalPullback a (polyEquiv P hc hp hl hr Y p).second⟩ := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing Y)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  exact PolynomialCocycleExtension.schemePoints_comp k P hc hp hl hr a p

theorem polyEquiv_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
    polyEquiv P hc hp hl hr X 1 = ⟨0,0⟩ := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  exact PolynomialCocycleExtension.schemePoints_one k P hc hp hl hr X

theorem polyEquiv_mul (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ PolynomialCocycleExtension.object k) :
    letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
    letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
    polyEquiv P hc hp hl hr X (p*q) = polyEquiv P hc hp hl hr X p * polyEquiv P hc hp hl hr X q := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  exact (PolynomialCocycleExtension.schemePointsMulEquiv k P hc hp hl hr X).map_mul p q

def baseValue {X : Over (NaiveOrthogonal.Base (A := k))} (a : X ⟶ H) : NaiveOrthogonal.globalRing X :=
  (AdditiveGroupScheme.schemePointsMulEquiv k X (a ≫ j)).toAdd

theorem baseValue_comp {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) (p : X ⟶ H) :
    NaiveOrthogonal.globalPullback a (baseValue j p) = baseValue j (a ≫ p) := by
  have hn := congrArg Multiplicative.toAdd (AdditiveGroupScheme.schemePoints_comp k a (p ≫ j))
  change (AdditiveGroupScheme.schemePointsMulEquiv k Y (a ≫ p ≫ j)).toAdd =
    NaiveOrthogonal.globalPullback a ((AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ j)).toAdd) at hn
  simpa only [baseValue,Category.assoc] using hn.symm

def comparison : E ⟶ PolynomialCocycleExtension.object k :=
  (polyEquiv P hc hp hl hr E).symm
    ⟨baseValue j f,GaExtensionSectionComparison.value f i hk s hs (𝟙 E)⟩

theorem comparison_id : polyEquiv P hc hp hl hr E
    (comparison f i hk s hs j P hc hp hl hr) =
      ⟨baseValue j f,GaExtensionSectionComparison.value f i hk s hs (𝟙 E)⟩ :=
  (polyEquiv P hc hp hl hr E).apply_symm_apply _

theorem comparison_points (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    polyEquiv P hc hp hl hr X
      (p ≫ comparison f i hk s hs j P hc hp hl hr) =
      ⟨baseValue j (p ≫ f),GaExtensionSectionComparison.value f i hk s hs p⟩ := by
  rw [polyEquiv_comp,comparison_id]
  ext
  · change NaiveOrthogonal.globalPullback p (baseValue j f) = baseValue j (p ≫ f)
    exact baseValue_comp j p f
  · change NaiveOrthogonal.globalPullback p (GaExtensionSectionComparison.value f i hk s hs (𝟙 E)) = _
    simpa only [Category.comp_id] using GaExtensionSectionComparison.value_comp f i hk s hs p (𝟙 E)

/-- Both projection maps commute. -/
theorem square_commutes : f ≫ j = comparison f i hk s hs j P hc hp hl hr ≫ PolynomialCocycleExtension.projection k := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k E).injective
  apply Multiplicative.toAdd.injective
  rw [PolynomialCocycleExtension.projection_points k P hc hp hl hr]
  change _ = (polyEquiv P hc hp hl hr E (comparison f i hk s hs j P hc hp hl hr)).first
  rw [comparison_id]
  rfl

variable (hu : η[H] ≫ s = η[E])
include hu in
theorem comparison_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
    (1 : X ⟶ E) ≫ comparison f i hk s hs j P hc hp hl hr = 1 := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  apply (polyEquiv P hc hp hl hr X).injective
  rw [comparison_points,polyEquiv_one P hc hp hl hr]
  ext
  · change baseValue j ((1 : X ⟶ E) ≫ f) = 0
    rw [MonObj.one_comp,baseValue,MonObj.one_comp,AdditiveGroupScheme.schemePoints_one]
  · exact GaExtensionSectionComparison.value_one f i hk s hs hu

include hu in
theorem comparison_kernel_points (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ AdditiveGroupScheme.object k) :
    polyEquiv P hc hp hl hr X
      (a ≫ i ≫ comparison f i hk s hs j P hc hp hl hr) =
      ⟨0,(AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd⟩ := by
  rw [← Category.assoc,comparison_points]
  ext
  · simp only [baseValue,Category.assoc,GaExtensionDifference.kernel_identity f i hk,
      MonObj.comp_one,MonObj.one_comp,AdditiveGroupScheme.schemePoints_one]
  · exact GaExtensionSectionComparison.value_kernel f i hk s hs hu a

include hu in
theorem witt_kernel (A B : LineRing (R := k)) (hA0 : line (0 : LineRing (R := k)) A = 0)
    (hB0 : line (0 : LineRing (R := k)) B = 0) :
    i ≫ comparison f i hk s hs j P hc hp hl hr ≫ PolynomialCocycleExtension.wittMap k A B = WittTwo.inclusion k := by
  have he := comparison_kernel_points f i hk s hs j P hc hp hl hr hu
    (AdditiveGroupScheme.object k) (𝟙 _)
  simp only [Category.id_comp] at he
  apply (WittTwo.schemePointsMulEquiv k (AdditiveGroupScheme.object k)).injective
  change PolynomialCocycleExtension.schemePointsMulEquiv k P hc hp hl hr (AdditiveGroupScheme.object k)
    (i ≫ comparison f i hk s hs j P hc hp hl hr) = _ at he
  rw [← Category.assoc,PolynomialCocycleExtension.wittMap_points k P hc hp hl hr,he]
  have hi := WittTwo.inclusion_points k (AdditiveGroupScheme.object k) (𝟙 _)
  simp only [Category.id_comp] at hi
  rw [hi]
  ext
  · exact value_zero A hA0
  · change _ + value B 0 = _
    rw [value_zero B hB0,add_zero]

variable (hC : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H),
  (AdditiveGroupScheme.schemePointsMulEquiv k X (GaExtensionSectionCocycle.defect f i hk s hs p q)).toAdd =
    -pairValue P (baseValue j p) (baseValue j q))
include hC in
theorem comparison_mul [IsCommMonObj E] (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E) :
    letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
    (p*q) ≫ comparison f i hk s hs j P hc hp hl hr =
      (p ≫ comparison f i hk s hs j P hc hp hl hr)*(q ≫ comparison f i hk s hs j P hc hp hl hr) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  letI : CommGroup (PolynomialCocycleExtension.Point P (NaiveOrthogonal.globalRing X)) := PolynomialCocycleExtension.Point.group P hc hp hl hr
  apply (polyEquiv P hc hp hl hr X).injective
  rw [comparison_points,polyEquiv_mul,comparison_points,comparison_points]
  ext
  · change baseValue j ((p*q) ≫ f) = baseValue j (p ≫ f) + baseValue j (q ≫ f)
    simp only [baseValue,MonObj.mul_comp,AdditiveGroupScheme.schemePoints_mul]
  · change GaExtensionSectionComparison.value f i hk s hs (p*q) = _
    rw [GaExtensionSectionComparison.value_mul,hC]
    change _ = GaExtensionSectionComparison.value f i hk s hs p + GaExtensionSectionComparison.value f i hk s hs q -
      pairValue P (baseValue j (p ≫ f)) (baseValue j (q ≫ f))
    rw [sub_eq_add_neg]

include hu hC in
theorem comparison_isMonHom [IsCommMonObj E] :
    letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
    IsMonHom (comparison f i hk s hs j P hc hp hl hr) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) := PolynomialCocycleExtension.groupObject k P hc hp hl hr
  constructor
  · rw [MonObj.one_eq_one]
    exact comparison_one f i hk s hs j P hc hp hl hr hu _
  · rw [MonObj.mul_eq_mul,comparison_mul f i hk s hs j P hc hp hl hr hC,
      MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- Every compatible scheme pair has a lift from same section. -/
def pullbackLift (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ H)
    (p : X ⟶ PolynomialCocycleExtension.object k) : X ⟶ E :=
  GaExtensionSectionComparison.reconstruct i s a ((AdditiveGroupScheme.schemePointsMulEquiv k X).symm
    (Multiplicative.ofAdd (polyEquiv P hc hp hl hr X p).second))

include hk hs in
theorem pullbackLift_projection (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ H)
    (p : X ⟶ PolynomialCocycleExtension.object k) : pullbackLift i s P hc hp hl hr X a p ≫ f = a :=
  GaExtensionSectionComparison.reconstruct_projection f i hk s hs _ _

theorem pullbackLift_value (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ H)
    (p : X ⟶ PolynomialCocycleExtension.object k) :
    GaExtensionSectionComparison.value f i hk s hs (pullbackLift i s P hc hp hl hr X a p) =
      (polyEquiv P hc hp hl hr X p).second := by
  rw [GaExtensionSectionComparison.value,pullbackLift,GaExtensionSectionComparison.coordinate_reconstruct]
  exact congrArg Multiplicative.toAdd ((AdditiveGroupScheme.schemePointsMulEquiv k X).apply_symm_apply _)

theorem pullbackLift_comparison (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ H)
    (p : X ⟶ PolynomialCocycleExtension.object k) (h : a ≫ j = p ≫ PolynomialCocycleExtension.projection k) :
    pullbackLift i s P hc hp hl hr X a p ≫ comparison f i hk s hs j P hc hp hl hr = p := by
  apply (polyEquiv P hc hp hl hr X).injective
  rw [comparison_points,pullbackLift_projection f i hk s hs P hc hp hl hr X a p]
  ext
  · have he := congrArg (fun m => (AdditiveGroupScheme.schemePointsMulEquiv k X m).toAdd) h
    rw [PolynomialCocycleExtension.projection_points k P hc hp hl hr] at he
    exact he
  · exact pullbackLift_value f i hk s hs P hc hp hl hr X a p

theorem pullbackLift_unique (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ H)
    (p : X ⟶ PolynomialCocycleExtension.object k) (m : X ⟶ E)
    (ha : m ≫ f = a) (hp0 : m ≫ comparison f i hk s hs j P hc hp hl hr = p) :
    m = pullbackLift i s P hc hp hl hr X a p := by
  apply GaExtensionSectionComparison.point_ext f i hk s hs
  · rw [pullbackLift_projection f i hk s hs P hc hp hl hr X a p,ha]
  · apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    change GaExtensionSectionComparison.value f i hk s hs m =
      GaExtensionSectionComparison.value f i hk s hs (pullbackLift i s P hc hp hl hr X a p)
    rw [pullbackLift_value f i hk s hs P hc hp hl hr X a p]
    have he := congrArg (fun z => (polyEquiv P hc hp hl hr X z).second) hp0
    rw [comparison_points] at he
    exact he

theorem isPullback : IsPullback f (comparison f i hk s hs j P hc hp hl hr) j (PolynomialCocycleExtension.projection k) := by
  exact IsPullback.of_isLimit (c := PullbackCone.mk f (comparison f i hk s hs j P hc hp hl hr)
    (square_commutes f i hk s hs j P hc hp hl hr))
    (PullbackCone.IsLimit.mk (square_commutes f i hk s hs j P hc hp hl hr)
      (fun t => pullbackLift i s P hc hp hl hr t.pt t.fst t.snd)
      (fun t => pullbackLift_projection f i hk s hs P hc hp hl hr t.pt t.fst t.snd)
      (fun t => pullbackLift_comparison f i hk s hs j P hc hp hl hr t.pt t.fst t.snd t.condition)
      (fun t m ha hp0 => pullbackLift_unique f i hk s hs j P hc hp hl hr t.pt t.fst t.snd m ha hp0))
end LocalDensityMass.GaExtensionPolynomialComparison
