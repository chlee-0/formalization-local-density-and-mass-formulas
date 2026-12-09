import LocalDensityMass.Foundations.FlagVarieties.Families.FlagAffineSlice
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertChartIndex

/-! Rational stability of the whole rank receivers under same chosen Borel.
No cell cover, filtration or invariant slice is inferred. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchubertStability
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- A linear equivalence preserving the reference retains the exact intersection dimension. -/
theorem finrank_inf_map (e : V ≃ₗ[k] V) (P R : Submodule k V)
    (hR : R.map e.toLinearMap = R) :
    finrank k ↥(P.map e.toLinearMap ⊓ R) = finrank k ↥(P ⊓ R) := by
  conv_lhs => rw [← hR,← Submodule.map_inf _ e.injective]
  exact e.finrank_map_eq _
end LocalDensityMass.SchubertStability

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {N : ℕ} (b : Basis (Fin N) k V) (r : Representation G b)

/-- A rational point of the whole flag stabilizer preserves each base-field subspace. -/
theorem flagClosed_field_stable (s : List (Submodule k V))
    (p : affine (A := k) k ⟶ flagClosedObject G b r s)
    (W : Submodule k V) (hW : W ∈ s) :
    W.map (fieldAction G b r (p ≫ flagClosedInclusion G b r s)).toLinearMap = W := by
  apply (subspaceIdeal_field_map_iff G b r W _).mp
  have h := (flagClosed_lift_iff G b r s _ (p ≫ flagClosedInclusion G b r s)).mp ⟨p,rfl⟩
  intro x hx
  have hi : subspaceIdeal G b r W ≤ flagIdeal G b r s := by
    change _ ≤ ⨆ U, ⨆ (_ : U ∈ s), subspaceIdeal G b r U
    exact le_iSup_of_le W (le_iSup_of_le hW le_rfl)
  have hx' : x ∈ flagIdeal G b r s := hi hx
  have hz := h hx'
  rw [← RepresentationProjectiveCharts.globalIso_coordinates] at hz
  have he := congrArg (NaiveOrthogonal.affineGlobalEquiv (A := k) k) hz
  have he' : ((NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom.comp
    (NaiveOrthogonal.affineOverHomEquiv (coordinateRing G) (affine (A := k) k)
      ((p ≫ flagClosedInclusion G b r s) ≫ (ComponentAffine.globalIso G).hom))) x = 0 := he.trans (map_zero _)
  rw [affine_field_coordinates] at he'
  exact he'
end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
open SubspaceGraphChart SchubertChartIndex
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K

/-- Same Borel preserves every reference in its chosen flag under the base-field action. -/
theorem quotientFieldBorelSchubert_reference_stable
    (b : kTest ⟶ (L.quotientFieldBorel D m hm K).object)
    (R : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hR : R ∈ L.quotientFieldBorelChevalleyFlag D m hm K) :
    R.map (SchemeLinear.fieldAction _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (b ≫ (L.quotientFieldBorel D m hm K).inclusion)).toLinearMap = R := by
  let E := L.quotientFieldIncidenceGroup D m hm K
  let e := L.quotientFieldBorelLineBasis D m hm K
  let r := L.quotientFieldBorelLineRepresentation D m hm K
  let f := L.quotientFieldBorelChevalleyFlag D m hm K
  let p : kTest ⟶ SchemeLinear.flagClosedObject E e r f :=
    b ≫ L.quotientFieldBorelFlagToClosed D m hm K
  have hp : p ≫ SchemeLinear.flagClosedInclusion E e r f =
      b ≫ (L.quotientFieldBorel D m hm K).inclusion := by
    change (b ≫ L.quotientFieldBorelFlagToClosed D m hm K) ≫
      L.quotientFieldBorelFlagClosedInclusion D m hm K = _
    exact (Category.assoc _ _ _).trans (congrArg (fun j => b ≫ j)
      (L.quotientFieldBorelFlagToClosed_triangle D m hm K))
  have h := SchemeLinear.flagClosed_field_stable E e r f p R hR
  have he := congrArg (fun z : kTest ⟶ E =>
    R.map (SchemeLinear.fieldAction E e r z).toLinearMap) hp
  exact he.symm.trans h

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  (bs : ∀ t : Fin s.length, Basis
    (Fin (finrank K (s.get t)) ⊕ Fin (finrank K (complement (s.get t)))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The rational transform is EXACTLY the base-field linear equivalence at each rank. -/
theorem quotientFieldFlagRationalSubspace_field_transform
    (g : SpecPoint ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) :
    (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
      (SchemeLinear.fieldAction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) (toUnit kTest ≫ g)).toLinearMap =
    L.quotientFieldFlagRationalSubspace D m hm K s bs
      (L.quotientFieldFlagClassTransform D m hm K s bs false g q) t := by
  have h := L.quotientFieldFlagRationalSubspace_transform D m hm K s bs false g q t
  have he := rationalOperator_fieldOperators _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) (bs t) (toUnit kTest ≫ g)
  change (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
    (SchemeLinear.fieldOperators _ _ _ _) = _
  exact (congrArg (fun f => (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map f) he).symm.trans h

/-- Same Borel retains the exact intersection dimensions at every own-rank stage. -/
theorem quotientFieldBorelSchubert_intersection_finrank
    (b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length)
    (R : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hR : R ∈ L.quotientFieldBorelChevalleyFlag D m hm K) :
    finrank K ↥(L.quotientFieldFlagRationalSubspace D m hm K s bs
      (L.quotientFieldFlagClassTransform D m hm K s bs false
        (b ≫ (L.quotientFieldBorel D m hm K).inclusion) q) t ⊓ R) =
    finrank K ↥(L.quotientFieldFlagRationalSubspace D m hm K s bs q t ⊓ R) := by
  rw [← L.quotientFieldFlagRationalSubspace_field_transform D m hm K s bs]
  apply SchubertStability.finrank_inf_map
  have h := L.quotientFieldBorelSchubert_reference_stable D m hm K (toUnit kTest ≫ b) R hR
  have he := congrArg (fun p : kTest ⟶ L.quotientFieldIncidenceGroup D m hm K =>
    R.map (SchemeLinear.fieldAction _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) p).toLinearMap)
    (Category.assoc (toUnit kTest) b (L.quotientFieldBorel D m hm K).inclusion)
  exact he.symm.trans h

/-- Whole rank receivers have equivalent UNIQUE rational lifts before and after same Borel action. -/
theorem quotientFieldBorelSchubert_rational_lift_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hR : ∀ U ∈ R, U ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (p : Fin s.length × Fin R.length → ℕ)
    (b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p = toUnit kTest ≫
        L.quotientFieldFlagClassEquiv D m hm K s bs
          (L.quotientFieldFlagClassTransform D m hm K s bs false
            (b ≫ (L.quotientFieldBorel D m hm K).inclusion) q)) ↔
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p = toUnit kTest ≫
        L.quotientFieldFlagClassEquiv D m hm K s bs q) := by
  rw [L.quotientFieldFlagSchubert_rational_iff,L.quotientFieldFlagSchubert_rational_iff]
  apply forall_congr'
  intro ia
  rw [L.quotientFieldBorelSchubert_intersection_finrank D m hm K s bs b q ia.1
    (R.get ia.2) (hR _ (List.get_mem _ _))]

/-- Rational Scheme maps have the same unique whole rank-receiver lift after the regular Borel action. -/
theorem quotientFieldBorelSchubert_points_lift_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hR : ∀ U ∈ R, U ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (p : Fin s.length × Fin R.length → ℕ)
    (b : kTest ⟶ (L.quotientFieldBorel D m hm K).object)
    (x : kTest ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p =
        lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) x ≫
          L.quotientFieldFiniteFlagTransform D m hm K s false) ↔
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p = x) := by
  let bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t) :=
    fun t => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t)
  let e := ConnectedOpenGroupImage.baseIso (k := K)
  let q := (L.quotientFieldFlagClassEquiv D m hm K s bs).symm (e.inv ≫ x)
  let a : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object := e.inv ≫ b
  have he : toUnit kTest = e.hom := Subsingleton.elim _ _
  have hx : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q = x := by
    rw [show L.quotientFieldFlagClassEquiv D m hm K s bs q = e.inv ≫ x from
      (L.quotientFieldFlagClassEquiv D m hm K s bs).apply_symm_apply _]
    rw [he]
    exact e.hom_inv_id_assoc x
  have hb : toUnit kTest ≫ a = b := by
    change toUnit kTest ≫ (e.inv ≫ b) = b
    rw [he]
    exact e.hom_inv_id_assoc b
  have ht : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs
      (L.quotientFieldFlagClassTransform D m hm K s bs false
        (a ≫ (L.quotientFieldBorel D m hm K).inclusion) q) =
        lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) x ≫
          L.quotientFieldFiniteFlagTransform D m hm K s false := by
    rw [L.quotientFieldFlagClassTransform_classifier,comp_lift_assoc]
    rw [← Category.assoc (toUnit kTest) a _,hb,hx]
  have h := L.quotientFieldBorelSchubert_rational_lift_iff D m hm K s bs R hR p a q
  rw [ht,hx] at h
  exact h

/-- A rational point of the closed receiver has a unique same-receiver output.
No stability certificate, order or complete profile is supplied. -/
theorem quotientFieldBorelSchubert_rational_stable
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hR : ∀ U ∈ R, U ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (p : Fin s.length × Fin R.length → ℕ)
    (b : kTest ⟶ (L.quotientFieldBorel D m hm K).object)
    (x : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p) :
    ∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p =
        lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion)
          (x ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p) ≫
            L.quotientFieldFiniteFlagTransform D m hm K s false := by
  apply (L.quotientFieldBorelSchubert_points_lift_iff D m hm K s R hR p b _).mpr
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R p
  have : Mono (L.quotientFieldFlagSchubertInclusion D m hm K s R p) := Over.mono_of_mono_left _
  exact ⟨x,rfl,fun z hz => (cancel_mono (L.quotientFieldFlagSchubertInclusion D m hm K s R p)).mp hz⟩

/-- Same chosen Borel supplies the prefix references and their rational stability internally.
Every profile and every rank table are permitted, including empty lists. -/
theorem quotientFieldBorelSchubertPrefix_receivers_stable :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈
        L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ (p : Fin s.length × Fin (prefixReferences e).length → ℕ)
        (b : kTest ⟶ (L.quotientFieldBorel D m hm K).object)
        (x : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) p),
        ∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) p,
          z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) p =
            lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion)
              (x ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) p) ≫
                L.quotientFieldFiniteFlagTransform D m hm K s false := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  refine ⟨N,e,he,?_⟩
  intro p b x
  apply L.quotientFieldBorelSchubert_rational_stable D m hm K s (prefixReferences e) _ p b x
  intro U hU
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hU
  exact he a

/-- Each rational rank-receiver point has a UNIQUE whole regular orbit map into that same receiver.
Reducedness is used only on same Borel. The receiver is not reduced or replaced. -/
theorem quotientFieldBorelSchubert_orbit_lift
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hR : ∀ U ∈ R, U ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (p : Fin s.length × Fin R.length → ℕ)
    (x : SpecPoint ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p) :
    ∃! z : (L.quotientFieldBorel D m hm K).object ⟶
        L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p =
        lift (L.quotientFieldBorel D m hm K).inclusion
          (toUnit _ ≫ x ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p) ≫
            L.quotientFieldFiniteFlagTransform D m hm K s false := by
  let B := L.quotientFieldBorelInAmbientConnected D m hm K
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
    change LocallyOfFiniteType B.object.hom
    rw [← B.inclusion.w]
    infer_instance
  letI : IsIntegral (L.quotientFieldBorel D m hm K).object.left :=
    BorelSubgroup.integral (L.quotientFieldAmbientConnectedObject D m hm K) B
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s R p
  letI : IsClosedImmersion i.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R p
  letI : Mono i := Over.mono_of_mono_left _
  let f : (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
    lift (L.quotientFieldBorel D m hm K).inclusion (toUnit _ ≫ x ≫ i) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false
  have hsub : Set.range f.left ⊆ Set.range i.left := by
    apply ProperAffineFixedSlice.range_subset_of_rational i f
    intro b
    let e := ConnectedOpenGroupImage.baseIso (k := K)
    obtain ⟨z,hz,_⟩ := L.quotientFieldBorelSchubert_rational_stable D m hm K s R hR p
      (e.hom ≫ b) (e.hom ≫ x)
    have he : (e.inv ≫ z) ≫ i = b ≫ f := by
      apply (cancel_epi e.hom).mp
      have ht : e.hom ≫ (b ≫ f) =
          lift ((e.hom ≫ b) ≫ (L.quotientFieldBorel D m hm K).inclusion)
            ((e.hom ≫ x) ≫ i) ≫ L.quotientFieldFiniteFlagTransform D m hm K s false := by
        simp only [f,← Category.assoc,comp_lift,comp_toUnit,toUnit_unit,Category.id_comp]
      rw [ht]
      exact (e.hom_inv_id_assoc (z ≫ i)).trans hz
    rw [← he]
    exact ⟨(e.inv ≫ z).left (IsLocalRing.closedPoint K),rfl⟩
  have hker : i.left.ker ≤ f.left.ker := ReducedOrbitClosure.ideal_le_ker f.left i.left.ker (by
    simpa only [Scheme.Hom.support_ker] using hsub.trans subset_closure)
  let z := Over.homMk (IsClosedImmersion.lift i.left f.left hker) (by
    rw [← i.w,← Category.assoc,IsClosedImmersion.lift_fac]
    exact f.w)
  have hz : z ≫ i = f := Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)
  exact ⟨z,hz,fun a ha => (cancel_mono i).mp (ha.trans hz.symm)⟩

/-- Same Borel supplies prefix references and whole orbitwise rank-receiver factors internally.
This is an orbit map at each rational point, not an action on arbitrary nonreduced receiver families. -/
theorem quotientFieldBorelSchubertPrefix_orbits_lift :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈
        L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ (p : Fin s.length × Fin (prefixReferences e).length → ℕ)
        (x : SpecPoint ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) p),
        ∃! z : (L.quotientFieldBorel D m hm K).object ⟶
            L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) p,
          z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) p =
            lift (L.quotientFieldBorel D m hm K).inclusion
              (toUnit _ ≫ x ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) p) ≫
                L.quotientFieldFiniteFlagTransform D m hm K s false := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  refine ⟨N,e,he,?_⟩
  intro p x
  apply L.quotientFieldBorelSchubert_orbit_lift D m hm K s (prefixReferences e) _ p x
  intro U hU
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hU
  exact he a
end LocalDensityMass.BasedLattice
