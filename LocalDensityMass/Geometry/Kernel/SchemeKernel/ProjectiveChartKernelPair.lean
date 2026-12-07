import LocalDensityMass.Foundations.Representations.ProjectiveLineCharacter

/-! Kernel pairs of the same local orbit chart. The entire
all-scheme Borel fibre condition supplies a unique inverse-difference lift;
no quotient representability, flatness or point-surjectivity is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.OrbitChartKernelPair
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {E H W C : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (j : H ⟶ E) [Mono j] (iW : W ⟶ E) [Mono iW] (f : W ⟶ C)
  (a : W ⊗ H ⟶ W)
  (ha : a ≫ iW = (fst W H ≫ iW) * (snd W H ≫ j))
  (hf : a ≫ f = fst W H ≫ f)
  (hF : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ W),
    p ≫ f = q ≫ f → ∃! h : X ⟶ H,h ≫ j = (p ≫ iW)⁻¹ * (q ≫ iW))

/-- Categorical pullback of the chart. -/
abbrev object := pullback f f

def difference : object f ⟶ E :=
  (pullback.fst f f ≫ iW)⁻¹ * (pullback.snd f f ≫ iW)

include hF in
/-- The unique subgroup lift on the whole universal pullback. -/
def differenceLift : object f ⟶ H :=
  Classical.choose (hF _ (pullback.fst f f) (pullback.snd f f) pullback.condition)

include hF in
theorem differenceLift_inclusion : differenceLift j iW f hF ≫ j = difference iW f :=
  (Classical.choose_spec (hF _ (pullback.fst f f) (pullback.snd f f) pullback.condition)).1

include hf in
/-- (p,h) maps to (p,p*h) through the same regular right translation. -/
def toPair : W ⊗ H ⟶ object f := pullback.lift (fst W H) a hf.symm

include hf in
theorem toPair_fst : toPair f a hf ≫ pullback.fst f f = fst W H := pullback.lift_fst _ _ _
include hf in
theorem toPair_snd : toPair f a hf ≫ pullback.snd f f = a := pullback.lift_snd _ _ _

include ha hf in
theorem toPair_snd_inclusion : toPair f a hf ≫ (pullback.snd f f ≫ iW) =
    (fst W H ≫ iW) * (snd W H ≫ j) := by
  rw [← Category.assoc,toPair_snd,ha]

include hF in
/-- The inverse retains first projection and the unique right difference. -/
def fromPair : object f ⟶ W ⊗ H := lift (pullback.fst f f) (differenceLift j iW f hF)
include hF in
theorem fromPair_fst : fromPair j iW f hF ≫ fst W H = pullback.fst f f := lift_fst _ _
include hF in
theorem fromPair_snd : fromPair j iW f hF ≫ snd W H = differenceLift j iW f hF := lift_snd _ _

include hF in
theorem fromPair_difference : fromPair j iW f hF ≫ (snd W H ≫ j) = difference iW f := by
  rw [← Category.assoc,fromPair_snd,differenceLift_inclusion]

include ha hf hF in
/-- Both inverse equations are whole morphism equations on schemes. -/
def iso : W ⊗ H ≅ object f where
  hom := toPair f a hf
  inv := fromPair j iW f hF
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.id_comp,Category.assoc,Category.assoc,fromPair_difference,
        difference,MonObj.comp_mul,GrpObj.comp_inv]
      rw [← Category.assoc,toPair_fst,toPair_snd_inclusion j iW f a ha hf]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · apply (cancel_mono iW).mp
      simp only [Category.id_comp,Category.assoc]
      rw [toPair_snd_inclusion j iW f a ha hf,MonObj.comp_mul]
      have hp : fromPair j iW f hF ≫ (fst W H ≫ iW) = pullback.fst f f ≫ iW := by
        rw [← Category.assoc,fromPair_fst]
      rw [hp,fromPair_difference,difference]
      exact mul_inv_cancel_left _ _

end LocalDensityMass.OrbitChartKernelPair

namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- Same chart map, already equal to the old whole chart. -/
def orbitChart (i : Fin n) : orbitCoordinateSource b E r v i ⟶
    affine (A := k) (chartRing (k := k) i) :=
  orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _

theorem orbitChart_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitCoordinateSource b E r v i) :
    q ≫ orbitChart b E r v i =
      normalizeCone b ((q ≫ orbitCoordinateInclusion b E r v i) ≫ coneOrbit b E r v) i
        (orbitSourceCoordinate_unit b E r v i q) :=
  orbitNormalization_on_tests b E r v i q

/-- Entire chart equality is exact orbit-class equality on this common unit chart. -/
theorem orbitChart_eq_iff (hv : PrimitiveProjective.Primitive v) (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ orbitCoordinateSource b E r v i) :
    p ≫ orbitChart b E r v i = q ≫ orbitChart b E r v i ↔
    RepresentationProjectiveOrbit.orbitClass E b r v hv X
      (p ≫ orbitCoordinateInclusion b E r v i) =
    RepresentationProjectiveOrbit.orbitClass E b r v hv X
      (q ≫ orbitCoordinateInclusion b E r v i) := by
  rw [orbitChart_on_tests,orbitChart_on_tests]
  let hp := orbitSourceCoordinate_unit b E r v i p
  let hq := orbitSourceCoordinate_unit b E r v i q
  have hp' : IsUnit ((RepresentationOrbit.arrays E b r X
      (p ≫ orbitCoordinateInclusion b E r v i)).matrix.mulVec (PrimitiveLine.extend _ v) i) := by
    simpa only [coneOrbit_coordinates] using hp
  have hq' : IsUnit ((RepresentationOrbit.arrays E b r X
      (q ≫ orbitCoordinateInclusion b E r v i)).matrix.mulVec (PrimitiveLine.extend _ v) i) := by
    simpa only [coneOrbit_coordinates] using hq
  have he := ratios_eq_iff_orbitClass_eq E b r v hv X
    (p ≫ orbitCoordinateInclusion b E r v i)
    (q ≫ orbitCoordinateInclusion b E r v i) i hp' hq' 
  have ht : ∀ (u z : Fin n → NaiveOrthogonal.globalRing X)
      (hu : IsUnit (u i)) (hz : IsUnit (z i)),u=z → ratios u i hu = ratios z i hz := by
    intro u z hu hz h
    cases h
    rfl
  have hP := ht _ _ hp hp' (coneOrbit_coordinates b E r v X (p ≫ orbitCoordinateInclusion b E r v i))
  have hQ := ht _ _ hq hq' (coneOrbit_coordinates b E r v X (q ≫ orbitCoordinateInclusion b E r v i))
  rw [← he]
  constructor
  · intro h
    have hc := congrArg (normalizedCoordinates i) h
    rw [normalizeCone_coordinates,normalizeCone_coordinates,hP,hQ] at hc
    exact hc
  · intro h
    apply normalizedHom_ext i
    rw [normalizeCone_coordinates,normalizeCone_coordinates,hP,hQ]
    exact h

/-- The same inclusion is a monomorphism. -/
theorem orbitCoordinateInclusion_mono (i : Fin n) :
    Mono (orbitCoordinateInclusion b E r v i) := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (orbitSourceOpen E b r v i).ι).mp (congrArg (fun f => f.left) h)

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (j : H ⟶ E) [IsMonHom j] [Mono j] (hv : PrimitiveProjective.Primitive v)
  (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔
      ∃! h : X ⟶ H,h ≫ j = p)

include hs in
/-- Same all-scheme stabilizer derives preservation of the line internally. -/
theorem chartStabilizer_line (X : Over (NaiveOrthogonal.Base (A := k))) (h : X ⟶ H) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays E b r X (h ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) =
        c • PrimitiveLine.extend _ v := by
  apply (RepresentationProjectiveOrbit.orbitClass_eq_base_iff E b r v hv X (h ≫ j)).mp
  exact (hs X (h ≫ j)).mpr ⟨h,rfl,fun q hq => (cancel_mono j).mp hq⟩

include hs in
/-- Equal whole chart values give a UNIQUE inverse-difference subgroup lift. -/
theorem orbitChart_fibres (i : Fin n)
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ orbitCoordinateSource b E r v i) :
    p ≫ orbitChart b E r v i = q ≫ orbitChart b E r v i ↔
    ∃! h : X ⟶ H,h ≫ j =
      (p ≫ orbitCoordinateInclusion b E r v i)⁻¹ *
        (q ≫ orbitCoordinateInclusion b E r v i) := by
  rw [orbitChart_eq_iff b E r v hv]
  constructor
  · intro he
    apply (hs X _).mp
    exact (RepresentationProjectiveOrbit.orbitClass_eq_iff_difference E b r v hv X _ _).mp he.symm
  · intro he
    have h := (RepresentationProjectiveOrbit.orbitClass_eq_iff_difference E b r v hv X _ _).mpr
      ((hs X _).mpr he)
    exact h.symm

include hs in
/-- Same local chart kernel pair with both projections. -/
def orbitChartKernelPairIso (i : Fin n) :
    orbitCoordinateSource b E r v i ⊗ H ≅
      pullback (orbitChart b E r v i) (orbitChart b E r v i) := by
  letI := orbitCoordinateInclusion_mono b E r v i
  exact OrbitChartKernelPair.iso j (orbitCoordinateInclusion b E r v i)
    (orbitChart b E r v i)
    (orbitSourceRightAction b E H r j v hv (chartStabilizer_line b E r v H j hv hs) i)
    (ha := orbitSourceRightAction_triangle b E H r j v hv (chartStabilizer_line b E r v H j hv hs) i)
    (hf := orbitSourceRightAction_chart b E H r j v hv (chartStabilizer_line b E r v H j hv hs) i)
    (hF := fun X p q h => (orbitChart_fibres b E r v H j hv hs i X p q).mp h)


include hs in
/-- Both projections: the first is the first product projection. -/
theorem orbitChartKernelPairIso_fst (i : Fin n) :
    (orbitChartKernelPairIso b E r v H j hv hs i).hom ≫
      pullback.fst (orbitChart b E r v i) (orbitChart b E r v i) =
        fst (orbitCoordinateSource b E r v i) H := pullback.lift_fst _ _ _

include hs in
/-- The second projection is the same regular right translation. -/
theorem orbitChartKernelPairIso_snd (i : Fin n) :
    (orbitChartKernelPairIso b E r v H j hv hs i).hom ≫
      pullback.snd (orbitChart b E r v i) (orbitChart b E r v i) =
    orbitSourceRightAction b E H r j v hv (chartStabilizer_line b E r v H j hv hs) i :=
  pullback.lift_snd _ _ _

include hs in
/-- The inverse subgroup coordinate has exact inverse-difference inclusion. -/
theorem orbitChartKernelPairIso_difference (i : Fin n) :
    (orbitChartKernelPairIso b E r v H j hv hs i).inv ≫ (snd _ _ ≫ j) =
      (pullback.fst (orbitChart b E r v i) (orbitChart b E r v i) ≫
        orbitCoordinateInclusion b E r v i)⁻¹ *
      (pullback.snd (orbitChart b E r v i) (orbitChart b E r v i) ≫
        orbitCoordinateInclusion b E r v i) := by
  letI := orbitCoordinateInclusion_mono b E r v i
  simp only [orbitChartKernelPairIso,OrbitChartKernelPair.iso,
    OrbitChartKernelPair.fromPair,lift_snd_assoc,
    OrbitChartKernelPair.differenceLift_inclusion,OrbitChartKernelPair.difference]

end LocalDensityMass.RepresentationProjectiveCharts
