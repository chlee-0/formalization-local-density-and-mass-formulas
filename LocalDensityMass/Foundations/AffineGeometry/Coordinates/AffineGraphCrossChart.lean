import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphClassification
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGraphTestChange

/-! Affine universal presentations agree across OLD charts in the same glued Scheme.
No open pivot cover or nonaffine classification is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Two whole source presentations force the mixed quotient composite to vanish. -/
theorem wholeIso_mixed_quotient_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {M G H E Q : C} (e : M ≅ G) (d : M ≅ H)
    (j : G ⟶ E) (l : H ⟶ E) (p : E ⟶ Q) (i : M ⟶ E)
    (he : e.hom ≫ j = i) (hd : d.hom ≫ l = i) (hz : l ≫ p = 0) : j ≫ p = 0 := by
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, he, ← hd, Category.assoc, hz, comp_zero, comp_zero]

variable {k V R S : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Injective coefficient change reflects whole graph incidence, without flatness. -/
theorem scalarGraph_le_reflect (a : R →ₐ[k] S) (ha : Function.Injective a)
    (b c : Basis (I ⊕ J) k V) (A B : Matrix J I R)
    (h : scalarGraph b S (A.map a) ≤ scalarGraph c S (B.map a)) :
    scalarGraph b R A ≤ scalarGraph c R B := by
  intro z hz
  have hb : LocalDensityMass.ScalarExtension.map a z ∈ scalarGraph b S (A.map a) := by
    rw [mem_scalarGraph] at hz ⊢
    intro j
    simpa only [scalarChange_repr, Matrix.map_apply, map_sum, map_mul] using congrArg a (hz j)
  have hc := h hb
  rw [mem_scalarGraph] at hc ⊢
  intro j
  apply ha
  simpa only [scalarChange_repr, Matrix.map_apply, map_sum, map_mul] using hc j

/-- Entire graph presentations of the same source determine the same scalar family. -/
theorem graphSheaf_presentations_family_eq (b c : Basis (I ⊕ J) k V)
    (A B : Matrix J I R) (M : (Spec (CommRingCat.of R)).Modules)
    (i : M ⟶ carrierSheaf (k := k) (V := V) R)
    (e d : M ≅ graphSheaf (I := I) R)
    (he : e.hom ≫ graphSheafInclusion b R A = i)
    (hd : d.hom ≫ graphSheafInclusion c R B = i) :
    scalarGraph b R A = scalarGraph c R B := by
  apply le_antisymm
  · exact (graphSheaf_incidence_zero_iff b R A c B).mp
      (wholeIso_mixed_quotient_zero e d _ _ _ i he hd (graphSheaf_zero c R B))
  · exact (graphSheaf_incidence_zero_iff c R B b A).mp
      (wholeIso_mixed_quotient_zero d e _ _ _ i hd he (graphSheaf_zero b R A))

variable (R : Type u) [CommRing R] [Algebra k R]
  (b c : Basis (I ⊕ J) k V)
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  (q r : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
  (hb : AffineUniversalPresentation R b M i q)
  (hc : AffineUniversalPresentation R c M i r)

include hb hc in
/-- Universal presentations force equality in the exact old section-ring convention. -/
theorem affineUniversalPresentation_cross_family :
    scalarGraph b (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) (coordinates q) =
      scalarGraph c (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) (coordinates r) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b M i q hb
  obtain ⟨d,hd⟩ := affineUniversalPresentation_graph R c M i r hc
  have h := graphSheaf_presentations_family_eq b c _ _ M i e d he hd
  exact le_antisymm
    (scalarGraph_le_reflect (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) R).injective b c _ _ h.le)
    (scalarGraph_le_reflect (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) R).injective c b _ _ h.ge)

include hb hc in
/-- Same OLD regular overlap lift, obtained from the whole universal presentations. -/
def affineUniversalPresentation_overlap :
    NaiveOrthogonal.affineTest (A := k) R ⟶ overlapObject (basisMatrix b c) :=
  familyLift b c _ q r (affineUniversalPresentation_cross_family R b c M i q r hb hc)

theorem affineUniversalPresentation_overlap_source :
    affineUniversalPresentation_overlap R b c M i q r hb hc ≫ overlapInclusion (basisMatrix b c) = q :=
  familyLift_source b c _ q r _

theorem affineUniversalPresentation_overlap_target :
    affineUniversalPresentation_overlap R b c M i q r hb hc ≫ overlapSender (basisMatrix b c) = r :=
  familyLift_target b c _ q r _

/-- The OLD overlap map is unique with both chart projections. -/
theorem affineUniversalPresentation_overlap_unique
    (z : NaiveOrthogonal.affineTest (A := k) R ⟶ overlapObject (basisMatrix b c))
    (hz : z ≫ overlapInclusion (basisMatrix b c) = q)
    (hr : z ≫ overlapSender (basisMatrix b c) = r) :
    z = affineUniversalPresentation_overlap R b c M i q r hb hc := by
  exact (Classical.choose_spec ((overlap_family_lift_iff b c _ q r).mpr
    (affineUniversalPresentation_cross_family R b c M i q r hb hc))).2 z ⟨hz,hr⟩

include hb hc in
/-- Universal presentations agree as Over arrows ACROSS old charts. -/
theorem affineUniversalPresentation_cross_glued :
    q ≫ basisGluedChartOver b = r ≫ basisGluedChartOver c :=
  (basisGluedChart_eq_iff _ b c q r).mpr
    (affineUniversalPresentation_cross_family R b c M i q r hb hc)

include hb hc in
/-- Their Scheme maps into the same old glued Scheme are equal. -/
theorem affineUniversalPresentation_cross_glued_left :
    q.left ≫ basisGluedChart b = r.left ≫ basisGluedChart c :=
  congrArg (fun f => f.left) (affineUniversalPresentation_cross_glued R b c M i q r hb hc)

include hb hc in
/-- The same determinant overlap domain is proved necessary, not assumed. -/
theorem affineUniversalPresentation_cross_pivot_unit :
    IsUnit (pivot ((basisMatrix b c).map
      (algebraMap k (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R))))
      (coordinates q)).det :=
  pivot_unit_of_scalarGraph_eq b c _ _ _
    (affineUniversalPresentation_cross_family R b c M i q r hb hc)

include hb hc in
/-- Existence and uniqueness use the same OLD regular overlap and both projections. -/
theorem affineUniversalPresentation_overlap_existsUnique :
    ∃! z : NaiveOrthogonal.affineTest (A := k) R ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapInclusion (basisMatrix b c) = q ∧
        z ≫ overlapSender (basisMatrix b c) = r :=
  (overlap_family_lift_iff b c _ q r).mpr
    (affineUniversalPresentation_cross_family R b c M i q r hb hc)

include hb in
/-- Isomorphic source families agree ACROSS charts through their whole diagrams. -/
theorem affineUniversalPresentation_cross_iso
    (N : (Spec (CommRingCat.of R)).Modules)
    (j : N ⟶ carrierSheaf (k := k) (V := V) R) (e : M ≅ N)
    (he : e.hom ≫ j = i) (hd : AffineUniversalPresentation R c N j r) :
    q ≫ basisGluedChartOver b = r ≫ basisGluedChartOver c :=
  affineUniversalPresentation_cross_glued R b c M i q r hb
    (affineUniversalPresentation_iso_transport R c M i N j e he r hd)

variable [IsIso (i ≫ graphSheafRetraction b R)] [IsIso (i ≫ graphSheafRetraction c R)]

/-- Two explicit OLD affine pivots give the same glued classifying arrow. -/
theorem affineFamilyPoint_cross_glued :
    affineFamilyPoint b R M i ≫ basisGluedChartOver b =
      affineFamilyPoint c R M i ≫ basisGluedChartOver c :=
  affineUniversalPresentation_cross_glued R b c M i _ _
    (affineFamilyPoint_presentation R b M i) (affineFamilyPoint_presentation R c M i)

theorem affineFamilyPoint_cross_glued_left :
    (affineFamilyPoint b R M i).left ≫ basisGluedChart b =
      (affineFamilyPoint c R M i).left ≫ basisGluedChart c :=
  congrArg (fun f => f.left) (affineFamilyPoint_cross_glued R b c M i)

omit [IsIso (i ≫ graphSheafRetraction c R)] in
/-- The glued classifier also respects source-family Isos across two pivot charts. -/
theorem affineFamilyPoint_cross_iso
    (N : (Spec (CommRingCat.of R)).Modules)
    (j : N ⟶ carrierSheaf (k := k) (V := V) R)
    [IsIso (j ≫ graphSheafRetraction c R)] (e : M ≅ N) (he : e.hom ≫ j = i) :
    affineFamilyPoint b R M i ≫ basisGluedChartOver b =
      affineFamilyPoint c R N j ≫ basisGluedChartOver c :=
  affineUniversalPresentation_cross_iso R b c M i _ _
    (affineFamilyPoint_presentation R b M i) N j e he
    (affineFamilyPoint_presentation R c N j)

end LocalDensityMass.SubspaceGraphChart
