import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceOverlap
import LocalDensityMass.Foundations.FlatDescent.ProjectiveTargetPullback
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairLocalized

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  {O : Over (NaiveOrthogonal.Base (A := k))} (d : O ⟶ puncturedCone b) [Mono d]

/-- The OLD triple localization square also holds over the SAME Spec k. -/
theorem triple_isPullback_over (t : Fin 3 → Fin n) (p : Fin 3) :
    IsPullback (affineMap (tripleRestrictOverlap (k := k) t p (p+1)))
      (affineMap (tripleRestrictOverlap (k := k) t p (p+2)))
      (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1))))
      (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))) :=
  IsPullback.of_map (Over.forget _) (by rw [tripleRestriction_inclusion,tripleRestriction_inclusion])
    (triple_isPullback (k := k) t p)

/-- Literal Zi pulled back along the SAME OLD triple localization. -/
abbrev orbitSliceTriple (t : Fin 3 → Fin n) (p : Fin 3) :=
  pullback (orbitSliceToChart b d (t p))
    (localizationInclusion (k := k) (tripleDenominator (k := k) t p))

def orbitSliceTripleInclusion (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSliceTriple b d t p ⟶ orbitSlice b d (t p) := pullback.fst _ _

def orbitSliceTripleToChart (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSliceTriple b d t p ⟶ affine (A := k) (tripleRing (k := k) t p) := pullback.snd _ _

instance orbitSliceTripleToChart_mono (t : Fin 3 → Fin n) (p : Fin 3) :
    Mono (orbitSliceTripleToChart b d t p) := by
  dsimp only [orbitSliceTripleToChart]
  infer_instance

instance orbitSliceTripleInclusion_mono (t : Fin 3 → Fin n) (p : Fin 3) :
    Mono (orbitSliceTripleInclusion b d t p) := by
  letI : Mono (localizationInclusion (k := k) (tripleDenominator (k := k) t p)) := by
    constructor
    intro X f g h
    apply Over.OverMorphism.ext
    letI := localizationInclusion_isOpenImmersion (k := k) (tripleDenominator (k := k) t p)
    exact (cancel_mono (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left).mp
      (congrArg (fun f => f.left) h)
  dsimp only [orbitSliceTripleInclusion]
  infer_instance

theorem orbitSliceTripleInclusion_open (t : Fin 3 → Fin n) (p : Fin 3) :
    IsOpenImmersion (orbitSliceTripleInclusion b d t p).left := by
  have hs := ((IsPullback.of_hasPullback (orbitSliceToChart b d (t p))
    (localizationInclusion (k := k) (tripleDenominator (k := k) t p))).map (Over.forget _)).flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hs
    (localizationInclusion_isOpenImmersion (k := k) _)

/-- Restrict to ANY of the three OLD pair localizations, including repetitions. -/
def orbitSliceTriplePairRestriction (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTriple b d t p ⟶ orbitSliceOverlap b d (t p) (t q) :=
  pullback.lift (orbitSliceTripleInclusion b d t p)
    (orbitSliceTripleToChart b d t p ≫ affineMap (tripleRestrictOverlap (k := k) t p q))
    (by rw [Category.assoc,tripleRestriction_inclusion];exact pullback.condition)

theorem orbitSliceTriplePairRestriction_projections (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTriplePairRestriction b d t p q ≫ orbitSliceOverlapInclusion b d (t p) (t q) =
      orbitSliceTripleInclusion b d t p ∧
    orbitSliceTriplePairRestriction b d t p q ≫ orbitSliceOverlapToChart b d (t p) (t q) =
      orbitSliceTripleToChart b d t p ≫ affineMap (tripleRestrictOverlap (k := k) t p q) :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

end LocalDensityMass.RepresentationProjectiveCharts
