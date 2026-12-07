import LocalDensityMass.Invariants.AuxiliaryPlaneTwistComponentFactor
import LocalDensityMass.Invariants.AuxiliaryPlaneTwistComponentResidue
import LocalDensityMass.Invariants.AuxiliaryPlaneTwistComponentTransport
import LocalDensityMass.Invariants.AuxiliaryPlaneTwistComponentStage

/-! In Lemma 7.9 (`lem:auxiliary-plane-twist`), the ordered extension transports
the relation on the reduced-kernel components. The normalized plane reflections
then evaluate the relation in the ambient group. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction NaiveOrthogonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "U(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelObject A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Family(" t ")" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n _ D L t)
section ProductAlgebra

private theorem reverseEnumeratedProduct {G : Type*} [CommMonoid G]
    (T : Finset ℕ) (e : Fin T.card ≃ ↥T) (labels : ↥T → G)
    (h : (∏ j : ↥T, labels j) = 1) :
    (((List.ofFn fun j : Fin T.card => j).reverse).map (labels ∘ e)).prod = 1 := by
  letI : Std.Commutative (fun a b : G => a * b) := ⟨mul_comm⟩
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn]
  exact (Fin.prod_ofFn (fun j => labels (e j))).trans
    ((Fintype.prod_equiv e _ labels (fun _ => rfl)).trans h)

private theorem transportedProduct {G H I : Type*} [Monoid G] [Monoid H]
    (xs : List I) (f : G →* H) (a : I → G) (b : I → H)
    (hf : ∀ x, f (a x) = b x) (h : (xs.map a).prod = 1) :
    (xs.map b).prod = 1 := by
  calc
    _ = (xs.map (f ∘ a)).prod := by
      exact congrArg (fun z : I → H => (xs.map z).prod) (funext fun x => (hf x).symm)
    _ = f ((xs.map a).prod) := by rw [map_list_prod, List.map_map] <;> rfl
    _ = _ := by rw [h, map_one]

private theorem classOfPlaneProduct {G H P I : Type*} [Monoid G] [Monoid H] [Monoid P]
    (xs : List I) (b : H →* G) (C : P →* G)
    (labels : I → H) (planes : I → P) (r : P)
    (hr : r = (xs.map planes).prod)
    (hp : ∀ j, C (planes j) = b (labels j))
    (h : (xs.map labels).prod = 1) : C r = 1 := by
  calc
    _ = C ((xs.map planes).prod) := congrArg C hr
    _ = (xs.map (C ∘ planes)).prod := by rw [map_list_prod, List.map_map] <;> rfl
    _ = (xs.map (b ∘ labels)).prod :=
      congrArg (fun z : I → G => (xs.map z).prod) (funext hp)
    _ = b ((xs.map labels).prod) := by rw [map_list_prod, List.map_map] <;> rfl
    _ = _ := by rw [h, map_one]

end ProductAlgebra

section Relation

attribute [local irreducible] BasedLattice.residualReducedKernelObject
  BasedLattice.geometricDilatationStage_identityDefect BasedLattice.multiHyperbolicSum

attribute [local instance] nativeBinaryUGroup nativeBinaryUAffine nativeBinaryUFinite
  nativeBinaryGLabels nativeBinaryLabelsGroup

local notation "Labels(" lat ", " i ", " h ")" =>
  ComponentGalois.Labels (K := AlgebraicClosure κ) (U(lat, i, h))

local notation "OddLabel(" K ", " i ", " h ", " Smoothness ", " ReductiveGroups ", " o ")" =>
  (@BasedLattice.oddUComponentLabelOfSmoothnessAndCentre
    A F κ commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ _ K D i h Smoothness ReductiveGroups o)

section Ordered

variable {k : ℕ} (t : Fin k → ℕ)

local notation "M" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n k D L t)
local notation "indices" => List.reverse (List.ofFn fun j : Fin k => j)

/-- The ordered reduced-kernel extension induces the map on component labels. -/
theorem orderedTwistPlaneLabels
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j))
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (hUp : TwistOrderedKernelExtension L D)
    (hodd : ∀ a : Fin k, t a ∈ L.oddResidualIndices D) :
    ∃ f : Labels(L, i, hi) →* Labels(M, j, hj),
      ∀ a : Fin k,
        f (OddLabel(L, i, hi, Smoothness, ReductiveGroups, ⟨t a, hodd a⟩)) =
        OddLabel(M, j, hj, Smoothness, ReductiveGroups,
          ⟨t a, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd a⟩) := by
  obtain ⟨v, hv, hvMon⟩ := hUp k t i j hi hj
  obtain ⟨f, hf, hfMon⟩ := orderedKernelComponentFactor L D t i j hi hj v hvMon
  obtain ⟨g, hg⟩ := orderedAmbientComponentFactor L D t i j hi
  have hSquare := orderedComponentSquare L D t i j hi hj v f g hv hf hg
  have hResidue : orderedFamilyResidueCompatibility L D t i j hi :=
    fun x => orderedFamilyResidue_integralPoint L D t i j hi x
  exact orderedTwistLabels_of_componentSquare L D t i j hi hj Smoothness ReductiveGroups
    f g hfMon hg hSquare hResidue hodd

/-- Proposition 4a evaluates the normalized integral plane witness. -/
private theorem terminalPlaneClass
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (hodd : ∀ j : Fin k, t j ∈ L.oddResidualIndices D)
    (m : ℕ) (hm : Bound(M, m)) (j : Fin k) :
    letI := (M).componentGroupStructure D m
    let o : ↥((M).oddResidualIndices D) :=
      ⟨t j, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd j⟩
    (M).integralIsometryComponentHom D m (twistPlaneReflectionPoint D L t j) =
      (M).uComponentLabelsToAmbientOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
        (OddLabel(M, m, hm, Smoothness, ReductiveGroups, o)) := by
  letI := (M).componentGroupStructure D m
  have hp : IsUnit ((M).integralQValue D.uniformizer (t j) (twistVector D L t j)) := by
    rw [twistVector_integralQValue]
    exact isUnit_one
  let o : ↥((M).oddResidualIndices D) :=
    ⟨t j, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd j⟩
  have ha := (M).oddComponentLabel_ambient D m hm Smoothness ReductiveGroups o
  have hr := (M).integralIsometryComponentHom_reflection D m (t j) (twistVector D L t j) hp
  exact hr.trans ha.symm

/-- At a terminal stage the relation is transported in the reduced-kernel
component group before the normalized plane classes are read in the ambient group. -/
private theorem terminalTwistComponent
    (mL : ℕ) (hmL : Bound(L, mL))
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (hodd : ∀ j : Fin k, t j ∈ L.oddResidualIndices D)
    (m : ℕ) (hm : Bound(M, m))
    (hUp : TwistOrderedKernelExtension L D)
    (relation :
      let a : Fin k → Labels(L, mL, hmL) := fun j => OddLabel(L, mL, hmL, Smoothness, ReductiveGroups, ⟨t j, hodd j⟩)
      (List.map a indices).prod = 1) :
    letI := (M).componentGroupStructure D m
    (M).integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1 := by
  letI := (M).componentGroupStructure D m
  let a : Fin k → Labels(L, mL, hmL) := fun j => OddLabel(L, mL, hmL, Smoothness, ReductiveGroups, ⟨t j, hodd j⟩)
  let b : Fin k → Labels(M, m, hm) := fun j =>
    OddLabel(M, m, hm, Smoothness, ReductiveGroups, ⟨t j, (multiHyperbolicSum_oddResidualIndices D L t).symm ▸ hodd j⟩)
  obtain ⟨f, hf⟩ := orderedTwistPlaneLabels L D t mL m hmL hm Smoothness ReductiveGroups hUp hodd
  have hM : (List.map b indices).prod = 1 :=
    transportedProduct indices f a b hf relation
  let inc : Labels(M, m, hm) →* (M).geometricComponentGroup D m :=
    (M).uComponentLabelsToAmbientOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  let C : Point (M).gram A →* (M).geometricComponentGroup D m :=
    (M).integralIsometryComponentHom D m
  let planes : Fin k → Point (M).gram A := twistPlaneReflectionPoint D L t
  have hp : ∀ j : Fin k, C (planes j) = inc (b j) :=
    terminalPlaneClass L D t Smoothness ReductiveGroups hodd m hm
  have hr : twistInvolutionNaivePoint D L t = (List.map planes indices).prod :=
    twistInvolutionNaivePoint_eq_planeProduct D L t
  exact classOfPlaneProduct indices inc C b planes (twistInvolutionNaivePoint D L t) hr hp hM

end Ordered

/-- The ordered kernel extension transports the labels even if the receiving
stage mM is nonterminal. -/
theorem scheme_twistInvolution_component_eq_one_of_relation
    (mL : ℕ) (hmL : Bound(L, mL))
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (hUp : TwistOrderedKernelExtension L D) :
    type_of% (@BasedLattice.twistInvolution_component_eq_one_of_relation.{u}
      A F κ commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF
      fieldκ finiteκ charTwoκ n L D mL hmL Smoothness ReductiveGroups) := by
  intro mM T hT relation
  classical
  let enumerate : Fin T.card ≃ ↥T := (T.orderIsoOfFin rfl).toEquiv
  let t : Fin T.card → ℕ := fun j => (enumerate j).val
  let M : BasedLattice A F (n + 2 * T.card) := Family(t)
  let m := M.geometricDilatationStage_identityDefect D 0
  let hm : Bound(M, m) := le_rfl
  let hodd : ∀ j : Fin T.card, t j ∈ L.oddResidualIndices D := fun j => hT (enumerate j).property
  letI : CommGroup (Labels(L, mL, hmL)) := by
    set_option trace.Meta.synthInstance true in
      exact @BasedLattice.uComponentCommGroupOfSmoothnessAndCentre A F κ
        commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF
        fieldκ finiteκ charTwoκ n L D mL hmL Smoothness ReductiveGroups
  let labels : ↥T → Labels(L, mL, hmL) := fun j =>
    L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups ⟨j.val, hT j.property⟩
  have hprod : (((List.ofFn fun j : Fin T.card => j).reverse).map (labels ∘ enumerate)).prod = 1 :=
    reverseEnumeratedProduct T enumerate labels relation
  letI := M.componentGroupStructure D m
  letI := M.componentGroupStructure D mM
  have ht : M.integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1 :=
    terminalTwistComponent L D t mL hmL Smoothness ReductiveGroups hodd m hm hUp hprod
  exact integralComponent_one_of_terminal M D m mM hm (twistInvolutionNaivePoint D L t) ht

end Relation

end LocalDensityMass.Manuscript.Section07
