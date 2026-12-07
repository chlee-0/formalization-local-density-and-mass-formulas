import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GraphAtlasQuotient

/-! Families in one affine pivot chart. The pivot hypothesis is explicit;
this file does not assert that these charts cover every locally split family. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (b : Basis (I ⊕ J) k V) (R : Type u) [CommRing R] [Algebra k R]

/-- Right coordinates of a normalized coefficient map. -/
def pivotMatrix (f : (I → R) →ₗ[R] (R ⊗[k] V)) : Matrix J I R :=
  fun j i => (b.baseChange R).equivFun (f (Pi.single i 1)) (Sum.inr j)

/-- The left-coordinate identity reconstructs the entire old graph embedding. -/
theorem pivotMatrix_embedding (f : (I → R) →ₗ[R] (R ⊗[k] V))
    (h : (scalarRetraction b R).comp f = LinearMap.id) :
    scalarEmbedding b R (pivotMatrix b R f) = f := by
  apply (Pi.basisFun R I).ext
  intro i
  apply (b.baseChange R).equivFun.injective
  funext t
  simp only [Pi.basisFun_apply]
  rw [show scalarEmbedding b R (pivotMatrix b R f) (Pi.single i 1) =
    (b.baseChange R).equivFun.symm (embedding (pivotMatrix b R f) (Pi.single i 1)) from rfl,
    LinearEquiv.apply_symm_apply]
  cases t with
  | inl l =>
    exact (congrArg (fun g : (I → R) →ₗ[R] (I → R) => g (Pi.single i 1) l) h).symm
  | inr j => simp [embedding, pivotMatrix, Matrix.mulVec, dotProduct]

/-- Recovering the coefficients of the OLD entire graph gives exactly its matrix. -/
theorem pivotMatrix_scalarEmbedding (A : Matrix J I R) :
    pivotMatrix b R (scalarEmbedding b R A) = A := by
  ext j i
  change (b.baseChange R).equivFun
    ((b.baseChange R).equivFun.symm (embedding A (Pi.single i 1))) (Sum.inr j) = A j i
  rw [LinearEquiv.apply_symm_apply]
  simp [embedding, Matrix.mulVec, dotProduct]

variable (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  [IsIso (i ≫ graphSheafRetraction b R)]

/-- The pivot projection, as an Iso. No frame is supplied. -/
def affineFamilySourceIso : M ≅ graphSheaf (I := I) R :=
  asIso (i ≫ graphSheafRetraction b R)

/-- Affine tilde full faithfulness recovers the whole normalized coefficient map. -/
def affineFamilyCoefficients : (I → R) →ₗ[R] (R ⊗[k] V) :=
  (tilde.fullyFaithfulFunctor.preimage
    ((affineFamilySourceIso b R M i).inv ≫ i)).hom

theorem affineFamilyCoefficients_map :
    (tilde.functor (CommRingCat.of R)).map
      (ModuleCat.ofHom (affineFamilyCoefficients b R M i)) =
        (affineFamilySourceIso b R M i).inv ≫ i :=
  tilde.fullyFaithfulFunctor.map_preimage _

theorem affineFamilyCoefficients_pivot :
    (scalarRetraction b R).comp (affineFamilyCoefficients b R M i) = LinearMap.id := by
  have h : (ModuleCat.ofHom (affineFamilyCoefficients b R M i) ≫
      ModuleCat.ofHom (scalarRetraction b R)) =
      𝟙 (ModuleCat.of R (I → R)) := by
    apply (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).map_injective
    rw [(tilde.functor (CommRingCat.of R)).map_id]
    rw [(tilde.functor (CommRingCat.of R)).map_comp, affineFamilyCoefficients_map]
    change ((affineFamilySourceIso b R M i).inv ≫ i) ≫ graphSheafRetraction b R = _
    rw [Category.assoc]
    exact (affineFamilySourceIso b R M i).inv_hom_id
  exact congrArg ModuleCat.Hom.hom h

/-- The unique matrix is extracted from the map and its pivot inverse. -/
def affineFamilyMatrix : Matrix J I R :=
  pivotMatrix b R (affineFamilyCoefficients b R M i)

/-- The forward comparison retains the whole family inclusion. -/
theorem affineFamilySourceIso_hom_inclusion :
    (affineFamilySourceIso b R M i).hom ≫
      graphSheafInclusion b R (affineFamilyMatrix b R M i) = i := by
  change (affineFamilySourceIso b R M i).hom ≫
    (tilde.functor (CommRingCat.of R)).map
      (ModuleCat.ofHom (scalarEmbedding b R (affineFamilyMatrix b R M i))) = i
  rw [show scalarEmbedding b R (affineFamilyMatrix b R M i) =
    affineFamilyCoefficients b R M i from
      pivotMatrix_embedding b R _ (affineFamilyCoefficients_pivot b R M i),
    affineFamilyCoefficients_map]
  exact (affineFamilySourceIso b R M i).hom_inv_id_assoc i

/-- The inverse comparison retains the same entire old graph inclusion. -/
theorem affineFamilySourceIso_inv_inclusion :
    (affineFamilySourceIso b R M i).inv ≫ i =
      graphSheafInclusion b R (affineFamilyMatrix b R M i) := by
  exact ((cancel_epi (affineFamilySourceIso b R M i).hom).mp
    (by simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      (affineFamilySourceIso_hom_inclusion b R M i).symm))

/-- Any whole comparison with the old graph forces the same matrix. -/
theorem affineFamilyMatrix_unique (A : Matrix J I R)
    (e : M ≅ graphSheaf (I := I) R)
    (h : e.hom ≫ graphSheafInclusion b R A = i) :
    A = affineFamilyMatrix b R M i := by
  have he : e.hom = (affineFamilySourceIso b R M i).hom := by
    change e.hom = i ≫ graphSheafRetraction b R
    exact ((congrArg (fun z => z ≫ graphSheafRetraction b R) h).symm.trans
      (by rw [Category.assoc, graphSheaf_retraction, Category.comp_id])).symm
  have hi : graphSheafInclusion b R A =
      graphSheafInclusion b R (affineFamilyMatrix b R M i) := by
    apply (cancel_epi e.hom).mp
    rw [h, he, affineFamilySourceIso_hom_inclusion]
  have hc : scalarEmbedding b R A =
      scalarEmbedding b R (affineFamilyMatrix b R M i) := by
    exact congrArg ModuleCat.Hom.hom
      (tilde.fullyFaithfulFunctor.map_injective hi)
  simpa only [pivotMatrix_scalarEmbedding] using congrArg (pivotMatrix b R) hc

/-- Every affine family with this explicit pivot has exactly one graph matrix. -/
theorem affineFamily_existsUnique :
    ∃! A : Matrix J I R, ∃ e : M ≅ graphSheaf (I := I) R,
      e.hom ≫ graphSheafInclusion b R A = i := by
  exact ⟨affineFamilyMatrix b R M i,
    ⟨affineFamilySourceIso b R M i, affineFamilySourceIso_hom_inclusion b R M i⟩,
    fun A ⟨e,h⟩ => affineFamilyMatrix_unique b R M i A e h⟩

/-- The same entire inclusion triangle survives every Scheme pullback. -/
theorem affineFamilySourceIso_pullback_inclusion {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    ((Scheme.Modules.pullback f).mapIso (affineFamilySourceIso b R M i)).hom ≫
      (Scheme.Modules.pullback f).map
        (graphSheafInclusion b R (affineFamilyMatrix b R M i)) =
      (Scheme.Modules.pullback f).map i := by
  exact ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
    (congrArg (Scheme.Modules.pullback f).map
      (affineFamilySourceIso_hom_inclusion b R M i))

/-- The affine source is killed by the OLD entire quotient of its recovered matrix. -/
theorem affineFamily_quotient_zero :
    i ≫ graphSheafProjection b R (affineFamilyMatrix b R M i) = 0 := by
  calc
    _ = (affineFamilySourceIso b R M i).hom ≫
        graphSheafInclusion b R (affineFamilyMatrix b R M i) ≫
        graphSheafProjection b R (affineFamilyMatrix b R M i) :=
      congrArg (fun z => z ≫ graphSheafProjection b R (affineFamilyMatrix b R M i))
        (affineFamilySourceIso_hom_inclusion b R M i).symm |>.trans (Category.assoc _ _ _)
    _ = 0 := by rw [graphSheaf_zero, comp_zero]

/-- The OLD entire quotient, with its cokernel property on this affine family. -/
def affineFamilyIsCokernel :
    IsColimit (CokernelCofork.ofπ
      (graphSheafProjection b R (affineFamilyMatrix b R M i))
      (affineFamily_quotient_zero b R M i)) := by
  haveI : Epi (graphSheafProjection b R (affineFamilyMatrix b R M i)) :=
    epi_of_epi_fac (graphSheaf_section b R (affineFamilyMatrix b R M i))
  have hc : IsColimit (CokernelCofork.ofπ
      (graphSheafProjection b R (affineFamilyMatrix b R M i))
      (graphSheaf_zero b R (affineFamilyMatrix b R M i))) :=
    Abelian.epiIsCokernelOfKernel _ (graphSheaf_kernel b R (affineFamilyMatrix b R M i))
  exact IsCokernel.ofIso
    (graphSheafInclusion b R (affineFamilyMatrix b R M i)) hc _
    (affineFamilySourceIso b R M i).symm (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using
      affineFamilySourceIso_inv_inclusion b R M i)
    (by simp only [CokernelCofork.π_ofπ, Iso.refl_hom, Category.id_comp, Category.comp_id])

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := k) (V := V) R ⟶ Q) (hπ : i ≫ π = 0)
  (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- An arbitrary cokernel family is compared with the same old entire quotient. -/
def affineFamilyQuotientIso : Q ≅ quotientSheaf (J := J) R :=
  hc.coconePointUniqueUpToIso (affineFamilyIsCokernel b R M i)

/-- The whole quotient projection is retained in the forward comparison. -/
theorem affineFamilyQuotientIso_hom_projection :
    π ≫ (affineFamilyQuotientIso b R M i π hπ hc).hom =
      graphSheafProjection b R (affineFamilyMatrix b R M i) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom hc
    (affineFamilyIsCokernel b R M i) WalkingParallelPair.one

/-- The whole quotient projection is retained in the inverse comparison. -/
theorem affineFamilyQuotientIso_inv_projection :
    graphSheafProjection b R (affineFamilyMatrix b R M i) ≫
      (affineFamilyQuotientIso b R M i π hπ hc).inv = π :=
  IsColimit.comp_coconePointUniqueUpToIso_inv hc
    (affineFamilyIsCokernel b R M i) WalkingParallelPair.one

/-- The recovered coefficients give a point of the EXACT old graph chart. -/
def affineFamilyPoint :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ object k I J :=
  point _ ((affineFamilyMatrix b R M i).map
    (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom)

/-- Both affine coordinate identifications are explicit in the old chart parameterization. -/
theorem affineFamilyPoint_coordinates :
    (coordinates (affineFamilyPoint b R M i)).map
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv =
      affineFamilyMatrix b R M i := by
  rw [affineFamilyPoint, point_coordinates]
  ext j l
  exact (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom_inv_id_apply _

/-- The old chart point is uniquely determined by the recovered whole family. -/
theorem affineFamilyPoint_unique
    (q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ object k I J)
    (h : (coordinates q).map (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv =
      affineFamilyMatrix b R M i) : q = affineFamilyPoint b R M i := by
  apply hom_ext
  apply_fun (fun A : Matrix J I Γ(Spec (CommRingCat.of R), ⊤) =>
    A.map (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv)
  · exact h.trans (affineFamilyPoint_coordinates b R M i).symm
  · intro A B hAB
    ext j l
    have hh := congrArg
      (fun r : R => (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom r)
      (congrArg (fun C : Matrix J I R => C j l) hAB)
    change (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom
      ((StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv (A j l)) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).hom
      ((StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv (B j l)) at hh
    have hx := congrArg
      (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(Spec (CommRingCat.of R), ⊤) => f (A j l))
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv_hom_id
    have hy := congrArg
      (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(Spec (CommRingCat.of R), ⊤) => f (B j l))
      (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv_hom_id
    exact hx.symm.trans (hh.trans hy)

/-- A unique old chart point classifies each family in this affine pivot. -/
theorem affineFamilyPoint_existsUnique :
    ∃! q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ object k I J,
      ∃ e : M ≅ graphSheaf (I := I) R,
        e.hom ≫ graphSheafInclusion b R
          ((coordinates q).map (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv) = i := by
  refine ⟨affineFamilyPoint b R M i, ⟨affineFamilySourceIso b R M i, ?_⟩, ?_⟩
  · rw [affineFamilyPoint_coordinates]
    exact affineFamilySourceIso_hom_inclusion b R M i
  · intro q ⟨e,he⟩
    exact affineFamilyPoint_unique b R M i q (affineFamilyMatrix_unique b R M i _ e he)

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- This pivot condition is EXACTLY existence and uniqueness of the old whole graph form. -/
theorem affineFamily_pivot_iff :
    IsIso (i ≫ graphSheafRetraction b R) ↔
      ∃! A : Matrix J I R, ∃ e : M ≅ graphSheaf (I := I) R,
        e.hom ≫ graphSheafInclusion b R A = i := by
  constructor
  · intro h
    letI := h
    exact affineFamily_existsUnique b R M i
  · rintro ⟨A, ⟨e,he⟩, _⟩
    have h : i ≫ graphSheafRetraction b R = e.hom :=
      (congrArg (fun z => z ≫ graphSheafRetraction b R) he).symm.trans
        (by rw [Category.assoc, graphSheaf_retraction, Category.comp_id])
    rw [h]
    infer_instance

end LocalDensityMass.SubspaceGraphChart
