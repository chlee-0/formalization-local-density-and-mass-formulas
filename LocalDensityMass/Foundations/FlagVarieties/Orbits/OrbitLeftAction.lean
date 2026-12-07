import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitGlobalQuotient
import LocalDensityMass.Foundations.Representations.QuotientLeftAction
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] overlapCentralQGroup overlapCentralQAffine overlapCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] overlapFieldQGroup overlapFieldQAffine overlapFieldQFT
open RepresentationProjectiveCharts TopologicalSpace
variable [IsAlgClosed K]
attribute [local instance] overlapGLGroup overlapOrbitMono overlapChartMono
  overlapSourceAffine overlapSourceFlat overlapSourceSurjective
  overlapOppositeAffine overlapOppositeFlat overlapOppositeSurjective


attribute [local instance] borelChartPairInclusionMono

/-- The whole regular sender on the quotient pullback to E×X. -/
def quotientFieldBorelOrbitLeftSender :
    pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K)) ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K) :=
  QuotientLeftAction.sender (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)

/-- Both pulled-back action projections and right invariance. -/
theorem quotientFieldBorelOrbitLeftSender_invariant :
    (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K))) ≫
      (L.quotientFieldBorelOrbitLeftSender D m hm K) =
    fst _ _ ≫ (L.quotientFieldBorelOrbitLeftSender D m hm K) := by
  apply QuotientLeftAction.sender_invariant (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorel D m hm K).inclusion
  · have h := (L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K
      (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K))).1
    simpa only [RightInvariantAffine.action,MonObj.comp_mul,← Category.assoc,lift_fst,lift_snd] using h
  · exact (L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K
      (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K))).2
  · exact L.quotientFieldBorelOrbitGlobalMap_invariant_tests D m hm K

/-- Regular left E action on the same glued quotient X. -/
def quotientFieldBorelOrbitLeftAction : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ⊗ (L.quotientFieldBorelOrbitGluedOver D m hm K) ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K) :=
  (L.quotientFieldBorelOrbitGlobalBaseChangeQuotient_exists_unique D m hm K
    (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K)) (L.quotientFieldBorelOrbitLeftSender D m hm K)
    (L.quotientFieldBorelOrbitLeftSender_invariant D m hm K)).choose

/-- Entire quotient pullback triangle, over same Spec K. -/
theorem quotientFieldBorelOrbitLeftAction_triangle :
    pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K)) ≫
      (L.quotientFieldBorelOrbitLeftAction D m hm K) =
    (L.quotientFieldBorelOrbitLeftSender D m hm K) :=
  (L.quotientFieldBorelOrbitGlobalBaseChangeQuotient_exists_unique D m hm K
    (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K)) (L.quotientFieldBorelOrbitLeftSender D m hm K)
    (L.quotientFieldBorelOrbitLeftSender_invariant D m hm K)).choose_spec.1

/-- Whole source equivariance on every scheme, without any lift premise. -/
theorem quotientFieldBorelOrbitLeftAction_equivariant_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (g e : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    lift g (e ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) =
      (g*e) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  QuotientLeftAction.equivariant_tests (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) _
    (L.quotientFieldBorelOrbitLeftAction_triangle D m hm K) g e

/-- The quotient cover of every receiver is epi. No global section is asserted. -/
theorem quotientFieldBorelOrbitLeftCover_epi
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K)) :
    Epi (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) x) := by
  letI := L.quotientFieldBorelOrbitGlobalBaseChangeMap_isRegularEpi D m hm K x
  infer_instance

/-- Whole unit identity on every scheme receiver. -/
theorem quotientFieldBorelOrbitLeftAction_one
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K)) :
    lift (1 : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) = x :=
  QuotientLeftAction.one (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) _
    (L.quotientFieldBorelOrbitLeftAction_equivariant_tests D m hm K)
    (L.quotientFieldBorelOrbitLeftCover_epi D m hm K) T x

/-- Whole multiplication identity on every scheme receiver. -/
theorem quotientFieldBorelOrbitLeftAction_mul
    (T : Over (NaiveOrthogonal.Base (A := K))) (g h : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (x : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K)) :
    lift (g*h) x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) =
      lift g (lift h x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K)) ≫
        (L.quotientFieldBorelOrbitLeftAction D m hm K) :=
  QuotientLeftAction.mul (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) _
    (L.quotientFieldBorelOrbitLeftAction_equivariant_tests D m hm K)
    (L.quotientFieldBorelOrbitLeftCover_epi D m hm K) T g h x

/-- Both inverse identities for every variable E point on every receiver. -/
theorem quotientFieldBorelOrbitLeftAction_inverse
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (x : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K)) :
    lift g⁻¹ (lift g x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K)) ≫
      (L.quotientFieldBorelOrbitLeftAction D m hm K) = x ∧
    lift g (lift g⁻¹ x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K)) ≫
      (L.quotientFieldBorelOrbitLeftAction D m hm K) = x :=
  QuotientLeftAction.inverse (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) _
    (L.quotientFieldBorelOrbitLeftAction_equivariant_tests D m hm K)
    (L.quotientFieldBorelOrbitLeftCover_epi D m hm K) T g x

/-- Exact canonical unitor diagram on the same X. -/
theorem quotientFieldBorelOrbitLeftAction_unitor :
    (η[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ (L.quotientFieldBorelOrbitGluedOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) = (λ_ (L.quotientFieldBorelOrbitGluedOver D m hm K)).hom :=
  cartesianAction_unit_diagram _ _ _
    (L.quotientFieldBorelOrbitLeftAction_one D m hm K _ (𝟙 _))

/-- Exact canonical associator diagram on the same X. -/
theorem quotientFieldBorelOrbitLeftAction_associator :
    (μ[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ (L.quotientFieldBorelOrbitGluedOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) =
      (α_ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelOrbitGluedOver D m hm K)).hom ≫ (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ◁ (L.quotientFieldBorelOrbitLeftAction D m hm K)) ≫
        (L.quotientFieldBorelOrbitLeftAction D m hm K) :=
  cartesianAction_associator_diagram _ _ _
    (L.quotientFieldBorelOrbitLeftAction_mul D m hm K)

/-- Canonical whole square uses the multiplication. -/
theorem quotientFieldBorelOrbitLeftAction_source :
    (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ◁ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) = μ[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  QuotientLeftAction.equivariant_diagram (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitLeftAction D m hm K)
    (L.quotientFieldBorelOrbitLeftAction_equivariant_tests D m hm K)

/-- Whole naturality for arbitrary changes of receiving scheme. -/
theorem quotientFieldBorelOrbitLeftAction_natural
    {T S : Over (NaiveOrthogonal.Base (A := K))} (f : S ⟶ T)
    (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (x : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K)) :
    f ≫ (lift g x ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K)) = lift (f ≫ g) (f ≫ x) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) :=
  QuotientLeftAction.natural (L.quotientFieldBorelOrbitLeftAction D m hm K) f g x

/-- Both regular inverse fields for every variable group point. -/
def quotientFieldBorelOrbitLeftTranslationIso
    {T : Over (NaiveOrthogonal.Base (A := K))} (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) : T ⊗ (L.quotientFieldBorelOrbitGluedOver D m hm K) ≅ T ⊗ (L.quotientFieldBorelOrbitGluedOver D m hm K) :=
  QuotientLeftAction.translationIso (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitLeftAction D m hm K)
    (L.quotientFieldBorelOrbitLeftAction_equivariant_tests D m hm K)
    (L.quotientFieldBorelOrbitLeftCover_epi D m hm K) g

/-- All FOUR whole translation projections, including the inverse group point. -/
theorem quotientFieldBorelOrbitLeftTranslationIso_projections
    {T : Over (NaiveOrthogonal.Base (A := K))} (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).hom ≫ fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) = fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) ∧
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).hom ≫ snd T (L.quotientFieldBorelOrbitGluedOver D m hm K) =
      lift (fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) ≫ g) (snd T (L.quotientFieldBorelOrbitGluedOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) ∧
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).inv ≫ fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) = fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) ∧
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).inv ≫ snd T (L.quotientFieldBorelOrbitGluedOver D m hm K) =
      lift (fst T (L.quotientFieldBorelOrbitGluedOver D m hm K) ≫ g⁻¹) (snd T (L.quotientFieldBorelOrbitGluedOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) :=
  ⟨(QuotientLeftAction.translation_projections (L.quotientFieldBorelOrbitLeftAction D m hm K) g).1,
    (QuotientLeftAction.translation_projections (L.quotientFieldBorelOrbitLeftAction D m hm K) g).2,
    (QuotientLeftAction.translation_projections (L.quotientFieldBorelOrbitLeftAction D m hm K) g⁻¹).1,
    (QuotientLeftAction.translation_projections (L.quotientFieldBorelOrbitLeftAction D m hm K) g⁻¹).2⟩

/-- Both whole translation inverse equations, on the same T×X. -/
theorem quotientFieldBorelOrbitLeftTranslationIso_inverses
    {T : Over (NaiveOrthogonal.Base (A := K))} (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).hom ≫
      (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).inv = 𝟙 _ ∧
    (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).inv ≫
      (L.quotientFieldBorelOrbitLeftTranslationIso D m hm K g).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- Every whole scheme sees the same Borel as the basepoint stabilizer. -/
theorem quotientFieldBorelOrbitLeftAction_stabilizer
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    lift g ((1 : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)) ≫ (L.quotientFieldBorelOrbitLeftAction D m hm K) = (1 : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ↔
      ∃! h : T ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ (L.quotientFieldBorel D m hm K).inclusion = g := by
  rw [L.quotientFieldBorelOrbitLeftAction_equivariant_tests,mul_one]
  have h := L.quotientFieldBorelOrbitGlobalMap_fibres_iff D m hm K T
    (1 : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) g
  simpa only [inv_one,one_mul,eq_comm] using h

end LocalDensityMass.BasedLattice
