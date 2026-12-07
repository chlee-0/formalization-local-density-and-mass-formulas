import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceTripleBasic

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

variable (tau : ∀ i j : Fin n, orbitSliceOverlap b d i j ⟶ orbitSliceOverlap b d j i)
  (htau : ∀ i j, tau i j ≫ orbitSliceOverlapToChart b d j i =
    orbitSliceOverlapToChart b d i j ≫ (overlapSchemeIso (k := k) i j).hom)

/-- The actual pair transition gives a whole point of the next ACTUAL slice. -/
def orbitSliceTripleChangedPoint (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTriple b d t p ⟶ orbitSlice b d (t q) :=
  orbitSliceTriplePairRestriction b d t p q ≫ tau (t p) (t q) ≫
    orbitSliceOverlapInclusion b d (t q) (t p)

include htau in
theorem orbitSliceTripleChangedPoint_chart (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTripleChangedPoint b d tau t p q ≫ orbitSliceToChart b d (t q) =
      (orbitSliceTripleToChart b d t p ≫ (tripleSchemeIso (k := k) t p q).hom) ≫
        localizationInclusion (k := k) (tripleDenominator (k := k) t q) := by
  have hi : orbitSliceOverlapInclusion b d (t q) (t p) ≫ orbitSliceToChart b d (t q) =
      orbitSliceOverlapToChart b d (t q) (t p) ≫
        localizationInclusion (k := k) (coordinate (k := k) (t q) (t p)) := pullback.condition
  unfold orbitSliceTripleChangedPoint
  rw [Category.assoc,Category.assoc,hi,← Category.assoc,← Category.assoc,
    Category.assoc (orbitSliceTriplePairRestriction b d t p q) (tau (t p) (t q))
      (orbitSliceOverlapToChart b d (t q) (t p)),htau,
    ← Category.assoc,(orbitSliceTriplePairRestriction_projections b d t p q).2]
  have ho := congrArg (fun f => orbitSliceTripleToChart b d t p ≫ f ≫
    localizationInclusion (k := k) (coordinate (k := k) (t q) (t p)))
      (tripleScheme_restricts_pair (k := k) t p q)
  simpa only [Category.assoc,tripleRestriction_inclusion] using ho

/-- Literal triple transition, built from the actual pair map and OLD whole triple map. -/
def orbitSliceTripleTransition (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTriple b d t p ⟶ orbitSliceTriple b d t q :=
  pullback.lift (orbitSliceTripleChangedPoint b d tau t p q)
    (orbitSliceTripleToChart b d t p ≫ (tripleSchemeIso (k := k) t p q).hom)
    (orbitSliceTripleChangedPoint_chart b d tau htau t p q)

theorem orbitSliceTripleTransition_projections (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTripleTransition b d tau htau t p q ≫ orbitSliceTripleInclusion b d t q =
      orbitSliceTripleChangedPoint b d tau t p q ∧
    orbitSliceTripleTransition b d tau htau t p q ≫ orbitSliceTripleToChart b d t q =
      orbitSliceTripleToChart b d t p ≫ (tripleSchemeIso (k := k) t p q).hom :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- ENTIRE actual pair-transition restriction; both maps have the SAME target Zqp. -/
theorem orbitSliceTripleTransition_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTripleTransition b d tau htau t p q ≫ orbitSliceTriplePairRestriction b d t q p =
      orbitSliceTriplePairRestriction b d t p q ≫ tau (t p) (t q) := by
  apply (cancel_mono (orbitSliceOverlapToChart b d (t q) (t p))).mp
  rw [Category.assoc,(orbitSliceTriplePairRestriction_projections b d t q p).2,
    ← Category.assoc,(orbitSliceTripleTransition_projections b d tau htau t p q).2,
    Category.assoc,← tripleScheme_restricts_pair,← Category.assoc,
    ← (orbitSliceTriplePairRestriction_projections b d t p q).2]
  simp only [Category.assoc,htau]

/-- Actual orbit-slice cocycle follows by native Mono cancellation, not point tests. -/
theorem orbitSliceTripleTransition_cocycle (t : Fin 3 → Fin n) (p q r : Fin 3) :
    orbitSliceTripleTransition b d tau htau t p q ≫ orbitSliceTripleTransition b d tau htau t q r =
      orbitSliceTripleTransition b d tau htau t p r := by
  apply (cancel_mono (orbitSliceTripleToChart b d t r)).mp
  rw [Category.assoc,(orbitSliceTripleTransition_projections b d tau htau t q r).2,
    ← Category.assoc,(orbitSliceTripleTransition_projections b d tau htau t p q).2,
    Category.assoc,tripleScheme_cocycle,(orbitSliceTripleTransition_projections b d tau htau t p r).2]

theorem orbitSliceTripleTransition_self (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSliceTripleTransition b d tau htau t p p = 𝟙 _ := by
  apply (cancel_mono (orbitSliceTripleToChart b d t p)).mp
  rw [(orbitSliceTripleTransition_projections b d tau htau t p p).2,Category.id_comp]
  change orbitSliceTripleToChart b d t p ≫ affineMap (tripleTransition (k := k) t p p) = _
  rw [tripleTransition_self]
  have hi : affineMap (AlgHom.id k (tripleRing (k := k) t p)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [hi,Category.comp_id]

def orbitSliceTripleTransitionIso (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceTriple b d t p ≅ orbitSliceTriple b d t q where
  hom := orbitSliceTripleTransition b d tau htau t p q
  inv := orbitSliceTripleTransition b d tau htau t q p
  hom_inv_id := (orbitSliceTripleTransition_cocycle b d tau htau t p q p).trans
    (orbitSliceTripleTransition_self b d tau htau t p)
  inv_hom_id := (orbitSliceTripleTransition_cocycle b d tau htau t q p q).trans
    (orbitSliceTripleTransition_self b d tau htau t q)

end LocalDensityMass.RepresentationProjectiveCharts
