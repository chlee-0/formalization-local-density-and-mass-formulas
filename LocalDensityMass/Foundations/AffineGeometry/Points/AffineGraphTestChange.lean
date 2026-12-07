import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphClassification

/-! Affine Scheme-test compatibility for the same pivot families. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Normalize both ends of a whole square by the same comparisons. -/
theorem wholeIso_normalized_test_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {E H E₂ H₂ : C} (i : E ⟶ H) (i₂ : E₂ ⟶ H₂)
    (a : E ≅ E₂) (c : H ≅ H₂) (h : i ≫ c.hom = a.hom ≫ i₂)
    {E' H' E₃ H₃ : D} (j : E' ⟶ H') (j₃ : E₃ ⟶ H₃)
    (d : F.obj E ≅ E') (e : F.obj H ≅ H')
    (a' : E' ≅ E₃) (c' : H' ≅ H₃)
    (ht : F.map i ≫ e.hom = d.hom ≫ j) (h' : j ≫ c'.hom = a'.hom ≫ j₃) :
    F.map i₂ ≫ (F.mapIso c.symm ≪≫ e ≪≫ c').hom =
      (F.mapIso a.symm ≪≫ d ≪≫ a').hom ≫ j₃ := by
  apply (cancel_epi (F.mapIso a).hom).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  have hm := congrArg F.map h
  simp only [Functor.map_comp] at hm
  have ha : F.map a.hom ≫ F.map a.inv = 𝟙 _ := (F.mapIso a).hom_inv_id
  have hc : F.map c.hom ≫ F.map c.inv = 𝟙 _ := (F.mapIso c).hom_inv_id
  rw [← reassoc_of% hm, reassoc_of% hc, reassoc_of% ht, h', reassoc_of% ha]

/-- A whole comparison transports along the normalized test square. -/
theorem wholeIso_family_test_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M G H : C} (e : M ≅ G) (j : G ⟶ H) (i : M ⟶ H)
    (h : e.hom ≫ j = i) {G' H' : D} (a : F.obj G ≅ G') (c : F.obj H ≅ H')
    (j' : G' ⟶ H') (ht : F.map j ≫ c.hom = a.hom ≫ j') :
    (F.mapIso e ≪≫ a).hom ≫ j' = F.map i ≫ c.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← ht, ← Category.assoc, ← F.map_comp, h]

variable {k V R S : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R)

/-- The OLD test comparison, normalized at both affine endpoints. -/
def affineTestGraphIso :
    (Scheme.Modules.pullback f.left).obj (graphSheaf (I := I) R) ≅ graphSheaf (I := I) S :=
  ((Scheme.Modules.pullback f.left).mapIso (affineReceivingGraphIso (k := k) (I := I) R)).symm ≪≫
    canonicalGraphSheafTestChangeIso (I := I) f ≪≫ affineReceivingGraphIso (k := k) (I := I) S

/-- The same old whole carrier test comparison, without any choice of basis. -/
def affineTestCarrierIso :
    (Scheme.Modules.pullback f.left).obj (carrierSheaf (k := k) (V := V) R) ≅
      carrierSheaf (k := k) (V := V) S :=
  ((Scheme.Modules.pullback f.left).mapIso (affineReceivingCarrierIso (k := k) (V := V) R)).symm ≪≫
    canonicalCarrierSheafTestChangeIso (V := V) f ≪≫ affineReceivingCarrierIso (k := k) (V := V) S

/-- The OLD own-rank quotient test comparison retains both affine endpoints. -/
def affineTestQuotientIso :
    (Scheme.Modules.pullback f.left).obj (quotientSheaf (J := J) R) ≅ quotientSheaf (J := J) S :=
  affineTestGraphIso (I := J) f

/-- Both old affine algebra normalizations commute with the affine test map. -/
theorem affineGlobalEquiv_naturality :
    (NaiveOrthogonal.affineGlobalEquiv (A := k) S).toAlgHom.comp (NaiveOrthogonal.globalPullback f) =
      (AffineEtaleReduction.coordinates R f).comp (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom := by
  apply AlgHom.ext
  intro z
  have h := Scheme.ΓSpecIso_naturality (Spec.preimage f.left)
  have hf : Spec.map (Spec.preimage f.left) = f.left := Spec.map_preimage f.left
  have h' := (congrArg (fun g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) =>
    g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) hf).symm.trans h
  exact congrArg (fun a : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of S => a z) h'

variable (b : Basis (I ⊕ J) k V)
  (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)

/-- The normalized test square retains the entire OLD inclusion. -/
theorem affineTestGraphIso_inclusion :
    (Scheme.Modules.pullback f.left).map (graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R))) ≫
      (affineTestCarrierIso (V := V) f).hom = (affineTestGraphIso (I := I) f).hom ≫
        graphSheafInclusion b S
          ((coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S)) := by
  exact wholeIso_normalized_test_square (Scheme.Modules.pullback f.left) _ _
    (affineReceivingGraphIso (k := k) (I := I) R) (affineReceivingCarrierIso (k := k) (V := V) R)
    (affineReceivingGraphIso_inclusion R b (coordinates q)) _ _
    (canonicalGraphSheafTestChangeIso (I := I) f) (canonicalCarrierSheafTestChangeIso (V := V) f)
    (affineReceivingGraphIso (k := k) (I := I) S) (affineReceivingCarrierIso (k := k) (V := V) S)
    (canonicalGraphSheafTestChange_inclusion f b q)
    (affineReceivingGraphIso_inclusion S b (coordinates (f ≫ q)))

/-- The same normalized test square retains the entire OLD quotient projection. -/
theorem affineTestQuotientIso_projection :
    (Scheme.Modules.pullback f.left).map (graphSheafProjection b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R))) ≫
      (affineTestQuotientIso (J := J) f).hom = (affineTestCarrierIso (V := V) f).hom ≫
        graphSheafProjection b S
          ((coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S)) := by
  exact wholeIso_normalized_test_square (Scheme.Modules.pullback f.left) _ _
    (affineReceivingCarrierIso (k := k) (V := V) R) (affineReceivingQuotientIso (k := k) (J := J) R)
    (affineReceivingGraphIso_projection R b (coordinates q)) _ _
    (canonicalCarrierSheafTestChangeIso (V := V) f) (canonicalQuotientSheafTestChangeIso (J := J) f)
    (affineReceivingCarrierIso (k := k) (V := V) S) (affineReceivingQuotientIso (k := k) (J := J) S)
    (canonicalGraphSheafTestChange_projection f b q)
    (affineReceivingGraphIso_projection S b (coordinates (f ≫ q)))

/-- The normalized entire old chart matrix has the affine scalar-change formula. -/
theorem affineChartMatrix_precompose :
    (coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S) =
      ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)).map
        (AffineEtaleReduction.coordinates R f) := by
  rw [coordinates_precompose]
  ext j l
  exact congrArg (fun a : NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R) →ₐ[k] S =>
    a (coordinates q j l)) (affineGlobalEquiv_naturality f)

variable (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)

/-- The arbitrary family is pulled through the exact same whole carrier comparison. -/
def affineFamilyTestInclusion :
    (Scheme.Modules.pullback f.left).obj M ⟶ carrierSheaf (k := k) (V := V) S :=
  (Scheme.Modules.pullback f.left).map i ≫ (affineTestCarrierIso (V := V) f).hom

variable [IsIso (i ≫ graphSheafRetraction b R)]

/-- The old arbitrary comparison retains its exact chart-point coordinates. -/
theorem affineFamilySourceIso_chart_inclusion :
    (affineFamilySourceIso b R M i).hom ≫ graphSheafInclusion b R
      ((coordinates (affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) = i := by
  have h := congrArg (graphSheafInclusion b R) (affineFamilyPoint_matrix R b M i)
  exact (congrArg (fun z => (affineFamilySourceIso b R M i).hom ≫ z) h).trans
    (affineFamilySourceIso_hom_inclusion b R M i)

/-- The pulled source has an OLD graph frame from the test comparison. -/
def affineFamilyTestSourceIso :
    (Scheme.Modules.pullback f.left).obj M ≅ graphSheaf (I := I) S :=
  (Scheme.Modules.pullback f.left).mapIso (affineFamilySourceIso b R M i) ≪≫ affineTestGraphIso (I := I) f

/-- The receiving whole inclusion is the OLD graph for the composite chart point. -/
theorem affineFamilyTestSourceIso_inclusion :
    (affineFamilyTestSourceIso f b M i).hom ≫ graphSheafInclusion b S
        ((coordinates (f ≫ affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S)) =
      affineFamilyTestInclusion f M i := by
  exact wholeIso_family_test_triangle (Scheme.Modules.pullback f.left)
    (affineFamilySourceIso b R M i) _ i (affineFamilySourceIso_chart_inclusion (b := b) (M := M) (i := i))
    (affineTestGraphIso (I := I) f) (affineTestCarrierIso (V := V) f) _
    (affineTestGraphIso_inclusion f b (affineFamilyPoint b R M i))

/-- Receiving pivot invertibility is PROVED from the same OLD split graph, not assumed. -/
theorem affineFamilyTest_pivot :
    IsIso (affineFamilyTestInclusion f M i ≫ graphSheafRetraction b S) :=
  wholeIso_pivot_of_presentation (affineFamilyTestSourceIso f b M i) _ _ _
    (graphSheaf_retraction b S _) (affineFamilyTestSourceIso_inclusion f b M i)

/-- The receiving matrix is extracted by the EXACT OLD construction with its PROVED pivot. -/
def affineFamilyTestMatrix : Matrix J I S :=
  @affineFamilyMatrix k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance b S inferInstance inferInstance
    ((Scheme.Modules.pullback f.left).obj M) (affineFamilyTestInclusion f M i)
    (affineFamilyTest_pivot f b M i)

/-- The receiving point is the exact OLD point with receiving pivot supplied by proof. -/
def affineFamilyTestPoint : NaiveOrthogonal.affineTest (A := k) S ⟶ object k I J :=
  @affineFamilyPoint k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance b S inferInstance inferInstance
    ((Scheme.Modules.pullback f.left).obj M) (affineFamilyTestInclusion f M i)
    (affineFamilyTest_pivot f b M i)

/-- The old classifying point is natural under every affine scheme test. -/
theorem affineFamilyPoint_testChange :
    affineFamilyTestPoint f b M i = f ≫ affineFamilyPoint b R M i := by
  apply Eq.symm
  apply @affineFamilyPoint_unique k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b S inferInstance inferInstance
    ((Scheme.Modules.pullback f.left).obj M) (affineFamilyTestInclusion f M i)
    (affineFamilyTest_pivot f b M i)
  exact (affineChartMatrix_sections (k := k) (I := I) (J := J) S _).symm.trans
    (@affineFamilyMatrix_unique k V inferInstance inferInstance inferInstance I J
      inferInstance inferInstance inferInstance inferInstance b S inferInstance inferInstance
      ((Scheme.Modules.pullback f.left).obj M) (affineFamilyTestInclusion f M i)
      (affineFamilyTest_pivot f b M i) _ (affineFamilyTestSourceIso f b M i)
      (affineFamilyTestSourceIso_inclusion f b M i))

/-- The receiving family has EXACTLY the old recovered matrix after affine scalar change. -/
theorem affineFamilyTestMatrix_eq :
    affineFamilyTestMatrix f b M i = (affineFamilyMatrix b R M i).map
      (AffineEtaleReduction.coordinates R f) := by
  have h := @affineFamilyMatrix_unique k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b S inferInstance inferInstance
    ((Scheme.Modules.pullback f.left).obj M) (affineFamilyTestInclusion f M i)
    (affineFamilyTest_pivot f b M i) _ (affineFamilyTestSourceIso f b M i)
    (affineFamilyTestSourceIso_inclusion f b M i)
  exact h.symm.trans ((affineChartMatrix_precompose f (affineFamilyPoint b R M i)).trans
    (congrArg (fun A : Matrix J I R => A.map (AffineEtaleReduction.coordinates R f))
      (affineFamilyPoint_matrix R b M i)))

/-- For every k-algebra map, the old classifying point is the Scheme composite. -/
theorem affineFamilyPoint_algebra_testChange (a : R →ₐ[k] S) :
    affineFamilyTestPoint (AffineEtaleReduction.affineMap a) b M i =
      AffineEtaleReduction.affineMap a ≫ affineFamilyPoint b R M i :=
  affineFamilyPoint_testChange (AffineEtaleReduction.affineMap a) b M i

/-- For every k-algebra map, the receiving old family matrix is EXACTLY A.map(a). -/
theorem affineFamilyTestMatrix_algebra (a : R →ₐ[k] S) :
    affineFamilyTestMatrix (AffineEtaleReduction.affineMap a) b M i =
      (affineFamilyMatrix b R M i).map a := by
  have h := affineFamilyTestMatrix_eq (AffineEtaleReduction.affineMap a) b M i
  exact h.trans (congrArg (fun z : R →ₐ[k] S => (affineFamilyMatrix b R M i).map z)
    (AffineEtaleReduction.coordinates_affineMap R a))

/-- The same Scheme arrow into the OLD glued atlas commutes with affine test change. -/
theorem affineFamilyPoint_glued_testChange :
    (affineFamilyTestPoint f b M i).left ≫ basisGluedChart b =
      f.left ≫ ((affineFamilyPoint b R M i).left ≫ basisGluedChart b) := by
  rw [affineFamilyPoint_testChange f b M i]
  exact Category.assoc _ _ _

end LocalDensityMass.SubspaceGraphChart
