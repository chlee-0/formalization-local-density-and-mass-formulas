import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineChartRightCoaction
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineUnipotentOrbitClosed
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedSubgroupOrbitChartAction
import Mathlib.Topology.LocalAtTarget

/-! Closedness of the subgroup orbit on its stable affine cover. -/

noncomputable section

universe u

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineChartSubgroupOrbit

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open AffineEtaleReduction AffineChartRightCoaction RetainedSubgroupOrbitChartAction

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Restrict

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
  {E S T : C}

/-- The right action restricted along the group morphism. -/
def restrictRightAction (a : E ⊗ S ⟶ E) (j : T ⟶ S) : E ⊗ T ⟶ E :=
  (E ◁ j) ≫ a

theorem restrictRightAction_apply (a : E ⊗ S ⟶ E) (j : T ⟶ S) {W : C}
    (x : W ⟶ E) (s : W ⟶ T) :
    lift x s ≫ restrictRightAction a j = lift x (s ≫ j) ≫ a := by
  rw [restrictRightAction, ← Category.assoc, lift_whiskerLeft]

variable [MonObj S] [MonObj T] (a : E ⊗ S ⟶ E) (j : T ⟶ S) [IsMonHom j]

private theorem restrict_one (h : ∀ {W : C} (x : W ⟶ E), lift x (1 : W ⟶ S) ≫ a = x)
    {W : C} (x : W ⟶ E) :
    lift x (1 : W ⟶ T) ≫ restrictRightAction a j = x := by
  rw [restrictRightAction_apply, MonObj.one_comp, h]

private theorem restrict_mul (h : ∀ {W : C} (x : W ⟶ E) (s t : W ⟶ S),
    lift x (s * t) ≫ a = lift (lift x s ≫ a) t ≫ a)
    {W : C} (x : W ⟶ E) (s t : W ⟶ T) :
    lift x (s * t) ≫ restrictRightAction a j =
      lift (lift x s ≫ restrictRightAction a j) t ≫ restrictRightAction a j := by
  rw [restrictRightAction_apply, MonObj.mul_comp, h, restrictRightAction_apply _ _ _ t,
    restrictRightAction_apply]

end Restrict

section Orbit

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {E : Over (NaiveOrthogonal.Base (A := k))}

private def scalarPoint : affine (A := k) H ⟶ affine (A := k) k :=
  affineMap (Algebra.ofId k H)

/-- The right orbit on the chart, with its constant rational point. -/
def rightOrbit (b : E ⊗ affine (A := k) H ⟶ E)
    (x : affine (A := k) k ⟶ E) : affine (A := k) H ⟶ E :=
  lift (scalarPoint ≫ x) (𝟙 _) ≫ b

variable [IsAffine E.left] (b : E ⊗ affine (A := k) H ⟶ E)
  (hone : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E),
    lift x (1 : W ⟶ affine (A := k) H) ≫ b = x)
  (hmul : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E)
    (s t : W ⟶ affine (A := k) H), lift x (s * t) ≫ b = lift (lift x s ≫ b) t ≫ b)

include hone hmul in
private theorem rightOrbit_closed_of_orbitMap
    (hclosed : letI := comoduleAlgebra E b hone hmul
      ∀ z : NaiveOrthogonal.globalRing E →ₐ[k] k,
        IsClosed (Set.range (AffineOrbitMap.orbitMap (H := H) z)))
    (x : affine (A := k) k ⟶ E) :
    IsClosed (Set.range (rightOrbit b x).left) := by
  let z := coordinates (NaiveOrthogonal.globalRing E) (x ≫ (ComponentAffine.globalIso E).hom)
  have hz : affineMap z ≫ (ComponentAffine.globalIso E).inv = x := by
    dsimp [z]
    rw [affineMap_coordinates, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he := orbitMap_eq E b hone hmul z
  rw [affineMap_comp, Category.assoc, hz] at he
  change _ = (rightOrbit b x ≫ (ComponentAffine.globalIso E).hom).left at he
  have hc := hclosed z
  rw [he] at hc
  have hpre :
      (ComponentAffine.globalIso E).hom.left ⁻¹' Set.range
        (rightOrbit b x ≫ (ComponentAffine.globalIso E).hom).left =
      Set.range (rightOrbit b x).left := by
    ext y
    constructor
    · rintro ⟨q, hq⟩
      let e := ComponentAffine.globalIso E
      have hh : Function.LeftInverse e.inv.left e.hom.left := by
        intro t
        exact congrArg (fun f : E ⟶ E => f.left t) e.hom_inv_id
      exact ⟨q, hh.injective hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, rfl⟩
  rw [← hpre]
  exact hc.preimage (ComponentAffine.globalIso E).hom.left.continuous

end Orbit

section Cover

variable {k H Q : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing Q] [HopfAlgebra k Q]
  {O : Over (NaiveOrthogonal.Base (A := k))}
  (a : affine (A := k) Q ⊗ O ⟶ O) (j : affine (A := k) H ⟶ affine (A := k) Q)

local notation "inc(" U ")" => OpenFactor.inclusion U

/-- The left orbit of the subgroup at a rational point of the retained orbit. -/
def leftOrbit (x : affine (A := k) k ⟶ O) : affine (A := k) H ⟶ O :=
  lift j (scalarPoint ≫ x) ≫ a

private theorem constant_value (x : affine (A := k) k ⟶ O) (q : (affine (A := k) H).left) :
    (scalarPoint ≫ x).left q = x.left (IsLocalRing.closedPoint k) := by
  change x.left (scalarPoint.left q) = _
  congr 1
  change (_ : PrimeSpectrum k) = _
  exact Subsingleton.elim _ _

private theorem mem_open_iff (U : O.left.Opens)
    (hs : a.left ⁻¹ᵁ U = (snd (affine (A := k) Q) O).left ⁻¹ᵁ U)
    (x : affine (A := k) k ⟶ O) (q : (affine (A := k) H).left) :
    (leftOrbit a j x).left q ∈ U ↔ x.left (IsLocalRing.closedPoint k) ∈ U := by
  change (lift j (scalarPoint ≫ x)).left q ∈ a.left ⁻¹ᵁ U ↔ _
  rw [hs]
  change (lift j (scalarPoint ≫ x) ≫ snd _ _).left q ∈ U ↔ _
  rw [lift_snd, constant_value]

variable [IsMonHom j]

private theorem inverse_range (x : affine (A := k) k ⟶ O) :
    Set.range ((lift j⁻¹ (scalarPoint ≫ x)) ≫ a).left =
      Set.range (leftOrbit a j x).left := by
  let i : affine (A := k) H ⟶ affine (A := k) H := (𝟙 _)⁻¹
  have hi : i ≫ i = 𝟙 _ := by
    change i ≫ (𝟙 _)⁻¹ = 𝟙 _
    rw [GrpObj.comp_inv, Category.comp_id, show i = (𝟙 _)⁻¹ from rfl, inv_inv]
  have hs : Function.Surjective i.left := by
    intro q
    exact ⟨i.left q, congrArg (fun f => f.left q) hi⟩
  have hj : i ≫ j = j⁻¹ := by
    change (𝟙 _)⁻¹ ≫ j = _
    rw [GrpObj.inv_comp, Category.id_comp]
  have hp : i ≫ (scalarPoint (k := k) (H := H)) = scalarPoint := by
    apply (coordinatesEquiv k).injective
    exact Subsingleton.elim _ _
  have he : i ≫ leftOrbit a j x = lift j⁻¹ (scalarPoint ≫ x) ≫ a := by
    rw [leftOrbit, ← Category.assoc, comp_lift, hj, ← Category.assoc, hp]
  rw [← he]
  change Set.range ((leftOrbit a j x).left ∘ i.left) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]

omit [IsMonHom j] in
private theorem chartOrbit_inclusion (U : O.left.Opens)
    (hs : a.left ⁻¹ᵁ U = (snd (affine (A := k) Q) O).left ⁻¹ᵁ U)
    (x : affine (A := k) k ⟶ OpenFactor.object U) :
    rightOrbit (restrictRightAction (restrictedRightAction a U hs) j) x ≫ inc(U) =
      lift j⁻¹ (scalarPoint ≫ x ≫ inc(U)) ≫ a := by
  rw [rightOrbit, restrictRightAction_apply, Category.id_comp,
    restrictedRightAction_apply, Category.assoc, restrictedLeftAction_inclusion,
    ← Category.assoc, lift_whiskerLeft, Category.assoc]

/-- On a stable cover, closedness of the restricted right orbit ranges gives the full left orbit
range. Each chart either contains the whole orbit or is disjoint from it. -/
theorem isClosed_range_leftOrbit_of_charts {I : Type*} (U : I → O.left.Opens)
    (hcover : iSup U = ⊤)
    (hs : ∀ i, a.left ⁻¹ᵁ U i = (snd (affine (A := k) Q) O).left ⁻¹ᵁ U i)
    (hclosed : ∀ (i : I) (x : affine (A := k) k ⟶ OpenFactor.object (U i)),
      IsClosed (Set.range (rightOrbit
        (restrictRightAction (restrictedRightAction a (U i) (hs i)) j) x).left))
    (x : affine (A := k) k ⟶ O) :
    IsClosed (Set.range (leftOrbit a j x).left) := by
  let hC : TopologicalSpace.IsOpenCover U := hcover
  apply (hC.isClosed_iff_coe_preimage).mpr
  intro i
  by_cases hxi : x.left (IsLocalRing.closedPoint k) ∈ U i
  · have hx : Set.range x.left ⊆ (U i : Set O.left) := by
      rintro _ ⟨q, rfl⟩
      have hq : q = IsLocalRing.closedPoint k := by
        change (_ : PrimeSpectrum k) = _
        exact Subsingleton.elim _ _
      rw [hq]
      exact hxi
    let xU := OpenFactor.lift x (U i) hx
    have hxU : xU ≫ inc(U i) = x := OpenFactor.lift_inclusion _ _ _
    let p := rightOrbit (restrictRightAction (restrictedRightAction a (U i) (hs i)) j) xU
    have hp := chartOrbit_inclusion a j (U i) (hs i) xU
    change p ≫ inc(U i) = _ at hp
    rw [hxU] at hp
    have hr : Set.range (p ≫ inc(U i)).left = Set.range (leftOrbit a j x).left :=
      congrArg (fun f => Set.range f.left) hp |>.trans (inverse_range a j x)
    rw [← hr]
    have he : (Subtype.val : ↥(U i : Set O.left) → O.left) ⁻¹' Set.range (p ≫ inc(U i)).left =
        Set.range p.left := by
      ext y
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q, Subtype.ext hq⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q, rfl⟩
    have hc : IsClosed (Set.range p.left) := hclosed i xU
    exact he.symm ▸ hc
  · have he : (Subtype.val : ↥(U i : Set O.left) → O.left) ⁻¹'
        Set.range (leftOrbit a j x).left = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨q, hq⟩
      have hm : (leftOrbit a j x).left q ∈ U i := hq ▸ y.property
      exact hxi ((mem_open_iff a j (U i) (hs i) x q).mp hm)
    exact he.symm ▸ isClosed_empty

end Cover


section Closedness

open TauCeti

variable {k H Q : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H]

/-- The closed affine orbit on the chart under the reduced unipotent acting group. -/
theorem isClosed_range_rightOrbit {E : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine E.left] [Algebra.FiniteType k (NaiveOrthogonal.globalRing E)]
    (b : E ⊗ affine (A := k) H ⟶ E)
    (hone : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E),
      lift x (1 : W ⟶ affine (A := k) H) ≫ b = x)
    (hmul : ∀ {W : Over (NaiveOrthogonal.Base (A := k))} (x : W ⟶ E)
      (s t : W ⟶ affine (A := k) H), lift x (s * t) ≫ b = lift (lift x s ≫ b) t ≫ b)
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) (x : affine (A := k) k ⟶ E) :
    IsClosed (Set.range (rightOrbit b x).left) := by
  refine rightOrbit_closed_of_orbitMap b hone hmul ?_ x
  let := comoduleAlgebra E b hone hmul
  exact fun z => AffineUnipotentOrbitClosed.isClosed_range_orbitMap (H := H) hH z

variable [CommRing Q] [HopfAlgebra k Q]
  {O : Over (NaiveOrthogonal.Base (A := k))} [LocallyOfFiniteType O.hom]
  (a : affine (A := k) Q ⊗ O ⟶ O) (j : affine (A := k) H ⟶ affine (A := k) Q)
  [IsMonHom j]

/-- Milne 17.64 on the stable affine cover gives the full image of the left subgroup orbit. -/
theorem isClosed_range_leftOrbit {I : Type*} (U : I → O.left.Opens)
    (hcover : iSup U = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (hs : ∀ i, a.left ⁻¹ᵁ U i = (snd (affine (A := k) Q) O).left ⁻¹ᵁ U i)
    (hunit : (η[affine (A := k) Q] ▷ O) ≫ a = (λ_ O).hom)
    (hmul : (μ[affine (A := k) Q] ▷ O) ≫ a =
      (α_ (affine (A := k) Q) (affine (A := k) Q) O).hom ≫ (affine (A := k) Q ◁ a) ≫ a)
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) (x : affine (A := k) k ⟶ O) :
    IsClosed (Set.range (leftOrbit a j x).left) := by
  refine isClosed_range_leftOrbit_of_charts a j U hcover hs ?_ x
  intro i y
  let E := OpenFactor.object (U i)
  let : IsAffine E.left := haff i
  let : LocallyOfFiniteType E.hom := by
    change LocallyOfFiniteType ((U i).ι ≫ O.hom)
    infer_instance
  let := ComponentAffine.globalFiniteType E
  exact isClosed_range_rightOrbit _ (restrict_one _ _ (fun z =>
    restrictedRightAction_one a (U i) (hs i) hunit z))
    (restrict_mul _ _ (fun z s t => restrictedRightAction_mul a (U i) (hs i) hmul z s t)) hH y

end Closedness

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineChartSubgroupOrbit
