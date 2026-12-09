import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGraphFamily
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GraphAtlasQuotient

/-! Exact affine receiving normalization for the same graph families. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Whole triangles descend through both maps of a functor unit comparison. -/
theorem wholeIso_throughUnit_triangle {C : Type*} [Category C]
    (F : C ⥤ C) (ε : F ≅ 𝟭 C) {E H E' H' : C}
    (i : E ⟶ H) (j : E' ⟶ H') (a : F.obj E ≅ F.obj E') (c : F.obj H ≅ F.obj H')
    (h : F.map i ≫ c.hom = a.hom ≫ F.map j) :
    i ≫ ((ε.app H).symm ≪≫ c ≪≫ ε.app H').hom =
      ((ε.app E).symm ≪≫ a ≪≫ ε.app E').hom ≫ j := by
  have hi : F.map i ≫ (ε.app H).hom = (ε.app E).hom ≫ i := ε.hom.naturality i
  have hj : F.map j ≫ (ε.app H').hom = (ε.app E').hom ≫ j := ε.hom.naturality j
  apply (cancel_epi (ε.app E).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← reassoc_of% hi, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, reassoc_of% h, hj]

/-- Composition of whole source and carrier comparisons retains the entire triangle. -/
theorem wholeIso_comp_triangle {C : Type*} [Category C] {G H K E F T : C}
    (i : G ⟶ E) (j : H ⟶ F) (k : K ⟶ T)
    (a : G ≅ H) (b : H ≅ K) (c : E ≅ F) (d : F ≅ T)
    (h : i ≫ c.hom = a.hom ≫ j) (h' : j ≫ d.hom = b.hom ≫ k) :
    i ≫ (c ≪≫ d).hom = (a ≪≫ b).hom ≫ k := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h, h']

/-- Whole triangles transport through the exact comparison of functors. -/
theorem wholeIso_precompose_triangle {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (σ : F ≅ G) {K E : C} (i : K ⟶ E) {S T : D}
    (a : G.obj K ≅ S) (c : G.obj E ≅ T) (j : S ⟶ T)
    (h : a.hom ≫ j = G.map i ≫ c.hom) :
    (σ.app K ≪≫ a).hom ≫ j = F.map i ≫ (σ.app E ≪≫ c).hom := by
  simp only [Iso.trans_hom, Category.assoc]
  have hn : F.map i ≫ (σ.app E).hom = (σ.app K).hom ≫ G.map i := σ.hom.naturality i
  rw [h, ← reassoc_of% hn]

/-- Mapping and composing whole comparisons retains their triangle. -/
theorem wholeIso_map_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {K E S T : C} (i : K ⟶ E) (j : S ⟶ T)
    (a : K ≅ S) (c : E ≅ T) (h : a.hom ≫ j = i ≫ c.hom)
    {S' T' : D} (b : F.obj S ≅ S') (d : F.obj T ≅ T') (j' : S' ⟶ T')
    (h' : b.hom ≫ j' = F.map j ≫ d.hom) :
    (F.mapIso a ≪≫ b).hom ≫ j' = F.map i ≫ (F.mapIso c ≪≫ d).hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [h', ← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc]

/-- Two exact whole comparisons identify the arbitrary family map. -/
theorem wholeIso_source_factor {C : Type*} [Category C] {M S U D E : C}
    (a : M ≅ S) (b : U ≅ S) (c : D ≅ E) (i : M ⟶ E) (j : S ⟶ E) (u : U ⟶ D)
    (h : b.hom ≫ j = u ≫ c.hom) (ha : a.hom ≫ j = i) :
    (a ≪≫ b.symm).hom ≫ u ≫ c.hom = i := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← h, Iso.inv_hom_id_assoc, ha]

/-- Exact whole quotient comparisons identify the arbitrary quotient projection. -/
theorem wholeIso_quotient_factor {C : Type*} [Category C] {E D Q T S : C}
    (c : E ≅ D) (a : Q ≅ S) (b : T ≅ S) (π : D ⟶ Q) (r : D ⟶ S) (u : E ⟶ T)
    (h : u ≫ b.hom = c.hom ≫ r) (ha : π ≫ a.hom = r) :
    π ≫ (a ≪≫ b.symm).hom = c.inv ≫ u := by
  apply (cancel_mono b.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [ha, h, Iso.inv_hom_id_assoc]

/-- Functors retain an exact three-arrow whole triangle. -/
theorem wholeFunctor_map_triple {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B E H : C} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ H)
    (d : A ⟶ H) (h : a ≫ b ≫ c = d) :
    F.map a ≫ F.map b ≫ F.map c = F.map d := by
  simpa only [Functor.map_comp] using congrArg F.map h

/-- Functors retain both sides of an exact whole square. -/
theorem wholeFunctor_map_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B E H : C} (a : A ⟶ B) (b : B ⟶ H) (c : A ⟶ E)
    (d : E ⟶ H) (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  simpa only [Functor.map_comp] using congrArg F.map h

/-- The inverse of the same quotient comparison retains its entire projection. -/
theorem wholeIso_inverse_projection {C : Type*} [Category C] {E D Q T : C}
    (c : E ≅ D) (a : Q ≅ T) (π : D ⟶ Q) (u : E ⟶ T)
    (h : π ≫ a.hom = c.inv ≫ u) : c.inv ≫ u ≫ a.inv = π := by
  rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (R : Type u) [CommRing R] [Algebra k R]

/-- The EXISTING affine algebra equivalence uses the section-ring inverse. -/
theorem affineGlobalEquiv_eq_sections :
    CommRingCat.ofHom (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom.toRingHom =
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom := rfl
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv).mp
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom = _
  rw [Iso.inv_hom_id, h]
  exact (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom_inv_id.symm

/-- The precise old affinization square, with both Scheme tests equal to identity. -/
theorem affineReceiving_square :
    (𝟙 (Spec (CommRingCat.of R))) ≫ (Spec (CommRingCat.of R)).toSpecΓ =
      (𝟙 _) ≫ Spec.map (CommRingCat.ofHom
        (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom.toRingHom) := by
  simp only [Category.id_comp]
  exact (SpecMap_ΓSpecIso_hom (CommRingCat.of R)).symm

/-- Exact affine comparison, using both identity-pullback maps. -/
def affineReceivingGraphIso :
    pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R))
      (Spec (CommRingCat.of R)).toSpecΓ ≅ graphSheaf (I := I) R :=
  (Scheme.Modules.pullbackId (Spec (CommRingCat.of R))).symm.app _ ≪≫
    graphSheafTestChangeIso (I := I) (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (𝟙 _) (Spec (CommRingCat.of R)).toSpecΓ (𝟙 _) (affineReceiving_square (k := k) R) ≪≫
    (Scheme.Modules.pullbackId (Spec (CommRingCat.of R))).app _

/-- Exact whole tensor-carrier comparison. No basis enters this map. -/
def affineReceivingCarrierIso :
    pulledCarrierSheaf (k := k) (V := V)
      (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R))
      (Spec (CommRingCat.of R)).toSpecΓ ≅ carrierSheaf (k := k) (V := V) R :=
  (Scheme.Modules.pullbackId (Spec (CommRingCat.of R))).symm.app _ ≪≫
    carrierSheafTestChangeIso (V := V) (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (𝟙 _) (Spec (CommRingCat.of R)).toSpecΓ (𝟙 _) (affineReceiving_square (k := k) R) ≪≫
    (Scheme.Modules.pullbackId (Spec (CommRingCat.of R))).app _

/-- The quotient has the same normalization at its finite right-block rank. -/
def affineReceivingQuotientIso :
    pulledQuotientSheaf (J := J) (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R))
      (Spec (CommRingCat.of R)).toSpecΓ ≅ quotientSheaf (J := J) R :=
  affineReceivingGraphIso (k := k) (I := J) R

variable (b : Basis (I ⊕ J) k V)
  (A : Matrix J I (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)))

/-- The entire old graph inclusion normalizes through the same affine comparisons. -/
theorem affineReceivingGraphIso_inclusion :
    letI : Algebra k (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) :=
      NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)
    (@pulledGraphSheafInclusion k V inferInstance inferInstance inferInstance I J inferInstance inferInstance
      b (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) inferInstance (NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)) A
      (Spec (CommRingCat.of R)) (Spec (CommRingCat.of R)).toSpecΓ) ≫
      (affineReceivingCarrierIso (k := k) (V := V) R).hom =
      (affineReceivingGraphIso (k := k) (I := I) R).hom ≫
        graphSheafInclusion b R (A.map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) := by
  letI : Algebra k (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) :=
    NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)
  exact wholeIso_throughUnit_triangle (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of R))))
    (Scheme.Modules.pullbackId _) _ _ _ _
    (graphSheafTestChange_inclusion (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (𝟙 _) (Spec (CommRingCat.of R)).toSpecΓ (𝟙 _) (affineReceiving_square (k := k) R) b A)

/-- The entire old quotient projection normalizes through those same comparisons. -/
theorem affineReceivingGraphIso_projection :
    letI : Algebra k (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) :=
      NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)
    (@pulledGraphSheafProjection k V inferInstance inferInstance inferInstance I J inferInstance inferInstance
      b (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) inferInstance (NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)) A
      (Spec (CommRingCat.of R)) (Spec (CommRingCat.of R)).toSpecΓ) ≫
      (affineReceivingQuotientIso (k := k) (J := J) R).hom =
      (affineReceivingCarrierIso (k := k) (V := V) R).hom ≫
        graphSheafProjection b R (A.map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) := by
  letI : Algebra k (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) :=
    NaiveOrthogonal.globalAlgebra (NaiveOrthogonal.affineTest (A := k) R)
  exact wholeIso_throughUnit_triangle (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of R))))
    (Scheme.Modules.pullbackId _) _ _ _ _
    (graphSheafTestChange_projection (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (𝟙 _) (Spec (CommRingCat.of R)).toSpecΓ (𝟙 _) (affineReceiving_square (k := k) R) b A)

variable (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)

/-- Pullback from the OLD chart to the old affine source, through canonical comparisons. -/
def affineChartGraphIso :
    (Scheme.Modules.pullback q.left).obj (chartGraphSheaf (k := k) (I := I) (J := J)) ≅
      graphSheaf (I := I) R :=
  canonicalGraphSheafTestChangeIso (I := I) q ≪≫ affineReceivingGraphIso (k := k) R

/-- Pullback of the same old chart carrier to the same entire affine tensor carrier. -/
def affineChartCarrierIso :
    (Scheme.Modules.pullback q.left).obj (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      carrierSheaf (k := k) (V := V) R :=
  canonicalCarrierSheafTestChangeIso (V := V) q ≪≫ affineReceivingCarrierIso (k := k) R

/-- The OLD chart quotient pulls to the affine quotient of its rank. -/
def affineChartQuotientIso :
    (Scheme.Modules.pullback q.left).obj (chartQuotientSheaf (k := k) (I := I) (J := J)) ≅
      quotientSheaf (J := J) R :=
  canonicalQuotientSheafTestChangeIso (J := J) q ≪≫ affineReceivingQuotientIso (k := k) R

/-- The chart comparison retains its whole old inclusion. -/
theorem affineChartGraphIso_inclusion :
    (Scheme.Modules.pullback q.left).map (chartGraphSheafInclusion b) ≫
      (affineChartCarrierIso (V := V) R q).hom =
      (affineChartGraphIso R q).hom ≫ graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) := by
  have h := canonicalGraphSheafTestChange_inclusion q b (𝟙 _)
  simp only [Category.comp_id] at h
  exact wholeIso_comp_triangle _ _ _ _ _ _ _ h
    (affineReceivingGraphIso_inclusion R b (coordinates q))

/-- The chart quotient comparison retains its whole old projection. -/
theorem affineChartGraphIso_projection :
    (Scheme.Modules.pullback q.left).map (chartGraphSheafProjection b) ≫
      (affineChartQuotientIso R q).hom =
      (affineChartCarrierIso (V := V) R q).hom ≫ graphSheafProjection b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) := by
  have h := canonicalGraphSheafTestChange_projection q b (𝟙 _)
  simp only [Category.comp_id] at h
  exact wholeIso_comp_triangle _ _ _ _ _ _ _ h
    (affineReceivingGraphIso_projection R b (coordinates q))

/-- Exact pullback of the same global source along the extracted chart arrow. -/
def affineAtlasGraphIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ≅ graphSheaf (I := I) R :=
  (Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm.app _ ≪≫
    (Scheme.Modules.pullback q.left).mapIso (atlasKernelChartIso b) ≪≫ affineChartGraphIso R q

/-- Exact comparison from the same global whole carrier to the same affine tensor carrier. -/
def affineAtlasCarrierIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅ carrierSheaf (k := k) (V := V) R :=
  (Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm.app _ ≪≫
    (Scheme.Modules.pullback q.left).mapIso (atlasCarrierChartIso b) ≪≫ affineChartCarrierIso R q

/-- Exact pullback of the same global quotient to the OLD own-rank affine quotient. -/
def affineAtlasQuotientIso :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)) ≅ quotientSheaf (J := J) R :=
  (Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm.app _ ≪≫
    (Scheme.Modules.pullback q.left).mapIso (atlasQuotientChartIso b) ≪≫ affineChartQuotientIso R q

/-- The global source pullback retains the whole affine inclusion. -/
theorem affineAtlasGraphIso_inclusion :
    (affineAtlasGraphIso R b q).hom ≫ graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) =
      (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map atlasKernelInclusion ≫
        (affineAtlasCarrierIso R b q).hom := by
  have h := wholeIso_map_triangle (Scheme.Modules.pullback q.left)
    ((Scheme.Modules.pullback (basisGluedChart b)).map
      (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)))
    (chartGraphSheafInclusion b) (atlasKernelChartIso b) (atlasCarrierChartIso b)
    (atlasKernelChartIso_hom_inclusion b) (affineChartGraphIso R q)
    (affineChartCarrierIso R q) _ (affineChartGraphIso_inclusion R b q).symm
  exact wholeIso_precompose_triangle
    (Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm atlasKernelInclusion
    _ _ _ h

/-- The global quotient pullback retains the whole affine projection. -/
theorem affineAtlasQuotientIso_projection :
    (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map atlasQuotientProjection ≫
        (affineAtlasQuotientIso R b q).hom =
      (affineAtlasCarrierIso R b q).hom ≫ graphSheafProjection b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) := by
  have h := wholeIso_map_triangle (Scheme.Modules.pullback q.left)
    ((Scheme.Modules.pullback (basisGluedChart b)).map
      (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J)))
    (chartGraphSheafProjection b) (atlasCarrierChartIso b) (atlasQuotientChartIso b)
    (atlasQuotientChartIso_hom_projection b).symm (affineChartCarrierIso R q)
    (affineChartQuotientIso R q) _ (affineChartGraphIso_projection R b q).symm
  exact (wholeIso_precompose_triangle
    (Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm atlasQuotientProjection
    _ _ _ h).symm

variable (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  [IsIso (i ≫ graphSheafRetraction b R)]

/-- The extracted affine point has the same matrix under the exact old k-algebra normalization. -/
theorem affineFamilyPoint_matrix :
    (coordinates (affineFamilyPoint b R M i)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R) =
      affineFamilyMatrix b R M i := by
  have h := affineFamilyPoint_coordinates b R M i
  convert h using 1
  ext j l
  exact congrArg (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of R =>
    f (coordinates (affineFamilyPoint b R M i) j l)) (affineGlobalEquiv_eq_sections (k := k) R)

/-- The arbitrary affine-pivot source is the universal source pullback. -/
def affineFamilyUniversalSourceIso :
    M ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) :=
  affineFamilySourceIso b R M i ≪≫ (affineAtlasGraphIso R b (affineFamilyPoint b R M i)).symm

/-- The universal pullback comparison recovers the whole family inclusion. -/
theorem affineFamilyUniversalSourceIso_inclusion :
    (affineFamilyUniversalSourceIso R b M i).hom ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom = i := by
  have h := affineAtlasGraphIso_inclusion R b (affineFamilyPoint b R M i)
  have hA := congrArg (graphSheafInclusion b R) (affineFamilyPoint_matrix R b M i)
  have h' := (congrArg (fun z => (affineAtlasGraphIso R b (affineFamilyPoint b R M i)).hom ≫ z) hA).symm.trans h
  exact wholeIso_source_factor (affineFamilySourceIso b R M i)
    (affineAtlasGraphIso R b (affineFamilyPoint b R M i))
    (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)) _ _ _ h'
    (affineFamilySourceIso_hom_inclusion b R M i)

/-- The inverse comparison retains the same whole inclusion and carrier. -/
theorem affineFamilyUniversalSourceIso_inv_inclusion :
    (affineFamilyUniversalSourceIso R b M i).inv ≫ i =
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom := by
  apply (cancel_epi (affineFamilyUniversalSourceIso R b M i).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  exact (affineFamilyUniversalSourceIso_inclusion R b M i).symm

/-- Every receiving Scheme pulls the whole universal triangle. -/
theorem affineFamilyUniversalSourceIso_pullback_inclusion {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    ((Scheme.Modules.pullback f).mapIso (affineFamilyUniversalSourceIso R b M i)).hom ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasKernelInclusion) ≫
      ((Scheme.Modules.pullback f).mapIso
        (affineAtlasCarrierIso R b (affineFamilyPoint b R M i))).hom =
      (Scheme.Modules.pullback f).map i := by
  exact wholeFunctor_map_triple (Scheme.Modules.pullback f) _ _ _ _
    (affineFamilyUniversalSourceIso_inclusion R b M i)

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := k) (V := V) R ⟶ Q) (hπ : i ≫ π = 0)
  (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- An arbitrary cokernel family is the same universal quotient pullback. -/
def affineFamilyUniversalQuotientIso :
    Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)) :=
  affineFamilyQuotientIso b R M i π hπ hc ≪≫
    (affineAtlasQuotientIso R b (affineFamilyPoint b R M i)).symm

/-- The universal quotient comparison recovers the whole quotient map. -/
theorem affineFamilyUniversalQuotientIso_projection :
    π ≫ (affineFamilyUniversalQuotientIso R b M i π hπ hc).hom =
      (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
        (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection := by
  have h := affineAtlasQuotientIso_projection R b (affineFamilyPoint b R M i)
  have hA := congrArg (graphSheafProjection b R) (affineFamilyPoint_matrix R b M i)
  have h' := h.trans (congrArg (fun z => (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom ≫ z) hA)
  exact wholeIso_quotient_factor (affineAtlasCarrierIso R b (affineFamilyPoint b R M i))
    (affineFamilyQuotientIso b R M i π hπ hc)
    (affineAtlasQuotientIso R b (affineFamilyPoint b R M i)) _ _ _ h'
    (affineFamilyQuotientIso_hom_projection b R M i π hπ hc)

/-- The inverse quotient comparison retains the same whole projection and carrier. -/
theorem affineFamilyUniversalQuotientIso_inv_projection :
    (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasQuotientProjection ≫
      (affineFamilyUniversalQuotientIso R b M i π hπ hc).inv = π := by
  exact wholeIso_inverse_projection _ _ _ _
    (affineFamilyUniversalQuotientIso_projection R b M i π hπ hc)

/-- Every receiving Scheme pulls the whole universal quotient triangle. -/
theorem affineFamilyUniversalQuotientIso_pullback_projection {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback f).map π ≫
      ((Scheme.Modules.pullback f).mapIso
        (affineFamilyUniversalQuotientIso R b M i π hπ hc)).hom =
      ((Scheme.Modules.pullback f).mapIso
        (affineAtlasCarrierIso R b (affineFamilyPoint b R M i))).inv ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection) := by
  exact wholeFunctor_map_square (Scheme.Modules.pullback f) _ _ _ _
    (affineFamilyUniversalQuotientIso_projection R b M i π hπ hc)

end LocalDensityMass.SubspaceGraphChart
