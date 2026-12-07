import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineGraphCrossChart
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphPivotCover

/-! Affine split families with an EXPLICIT frame.
The finite principal opens below belong to the same affine base. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct ChangeOfRings
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A square with invertible comparison and target map forces the map invertible. -/
theorem wholeIso_endomorphism_of_square {C : Type*} [Category C] {M N : C}
    (e : M ≅ N) (g : M ⟶ M) (h : N ⟶ N) [IsIso h]
    (he : g ≫ e.hom = e.hom ≫ h) : IsIso g := by
  have hg : g = e.hom ≫ h ≫ e.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun t => t ≫ e.inv) he
  rw [hg]
  infer_instance

/-- A coefficient frame transports the entire pivot factorization. -/
theorem wholeIso_frame_factor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {G E : C} {M : D} (e : M ≅ F.obj G) (i : M ⟶ F.obj E)
    (g : G ⟶ E) (r : E ⟶ G) (T : G ⟶ G)
    (hg : F.map g = e.inv ≫ i) (hT : g ≫ r = T) :
    i ≫ F.map r = e.hom ≫ F.map T := by
  rw [← hT, F.map_comp, hg, ← Category.assoc, ← Category.assoc, e.hom_inv_id, Category.id_comp]

/-- Pulling an entire factorization through an Iso retains invertibility of its last factor. -/
theorem wholeIso_mapped_factor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M G : C} (e : M ≅ G) (j : G ⟶ G) (i : M ⟶ G)
    (h : i = e.hom ≫ j) (hj : IsIso (F.map j)) : IsIso (F.map i) := by
  letI := hj
  rw [h, F.map_comp]
  infer_instance

/-- The same whole retraction square turns the pulled pivot into the exact receiving pivot. -/
theorem wholeIso_receiving_pivot {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M E G : C} (i : M ⟶ E) (r : E ⟶ G)
    {E' G' : D} (c : F.obj E ≅ E') (a : F.obj G ≅ G') (r' : E' ⟶ G')
    (h : F.map r ≫ a.hom = c.hom ≫ r') (hp : IsIso (F.map (i ≫ r))) :
    IsIso ((F.map i ≫ c.hom) ≫ r') := by
  letI := hp
  rw [Category.assoc, ← h, ← Category.assoc, ← F.map_comp]
  infer_instance

variable {k V R S : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The same basis with its two coordinate blocks interchanged. -/
def flippedBasis (b : Basis (I ⊕ J) k V) : Basis (J ⊕ I) k V :=
  b.reindex (Equiv.sumComm I J)

theorem flippedBasis_baseChange (b : Basis (I ⊕ J) k V) :
    (flippedBasis b).baseChange R = (b.baseChange R).reindex (Equiv.sumComm I J) := by
  ext t
  simp only [flippedBasis, Basis.baseChange_apply, Basis.reindex_apply]

/-- The OLD left retraction is exactly the OLD zero-graph quotient in the swapped basis. -/
theorem graphSheafRetraction_flipped (b : Basis (I ⊕ J) k V) :
    graphSheafProjection (flippedBasis b) R (0 : Matrix I J R) = graphSheafRetraction b R := by
  apply congrArg ((tilde.functor (CommRingCat.of R)).map)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext l
  change scalarQuotient (flippedBasis b) R 0 z l = scalarRetraction b R z l
  change ((flippedBasis b).baseChange R).equivFun z (Sum.inr l) -
    (∑ t, (0 : R) * ((flippedBasis b).baseChange R).equivFun z (Sum.inl t)) =
      (b.baseChange R).equivFun z (Sum.inl l)
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, flippedBasis_baseChange,
    Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr]


/-- The exact old normalized carrier comparison commutes with the OLD pivot retraction. -/
theorem affineTestGraphIso_retraction
    (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R)
    (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback f.left).map (graphSheafRetraction b R) ≫
      (affineTestGraphIso (I := I) f).hom =
        (affineTestCarrierIso (V := V) f).hom ≫ graphSheafRetraction b S := by
  have h := affineTestQuotientIso_projection f (flippedBasis b)
    (point (NaiveOrthogonal.affineTest (A := k) R) (0 : Matrix I J _))
  have hR : (coordinates (point (NaiveOrthogonal.affineTest (A := k) R)
      (0 : Matrix I J _))).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R) = 0 := by
    ext l t
    simp only [point_coordinates, Matrix.map_apply, Matrix.zero_apply, map_zero]
  have hS : (coordinates (f ≫ point (NaiveOrthogonal.affineTest (A := k) R)
      (0 : Matrix I J _))).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S) = 0 := by
    ext l t
    simp only [coordinates_precompose, point_coordinates, Matrix.map_apply, Matrix.zero_apply, map_zero]
  rw [hR, hS, graphSheafRetraction_flipped, graphSheafRetraction_flipped] at h
  exact h

/-- Unit determinant gives the coefficient-module Iso with its matrix map. -/
def matrixModuleIso (T : Matrix I I R) (h : IsUnit T.det) :
    ModuleCat.of R (I → R) ≅ ModuleCat.of R (I → R) where
  hom := ModuleCat.ofHom T.toLin'
  inv := ModuleCat.ofHom T⁻¹.toLin'
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext l
    change (T⁻¹.mulVec (T.mulVec x)) l = x l
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext l
    change (T.mulVec (T⁻¹.mulVec x)) l = x l
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

/-- Scalar extension of every square matrix retains the entire coefficient map. -/
theorem extendMatrix_triangle (a : R →ₐ[k] S) (T : Matrix I I R) :
    (ModuleCat.extendScalars a.toRingHom).map (ModuleCat.ofHom T.toLin') ≫
      (extendPiIso a I).hom = (extendPiIso a I).hom ≫ ModuleCat.ofHom (T.map a).toLin' := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendPiIso a I).hom ((1 : S) ⊗ₜ[R,a.toRingHom] (T.mulVec x)) =
    (T.map a).mulVec ((extendPiIso a I).hom ((1 : S) ⊗ₜ[R,a.toRingHom] x))
  rw [extendPiIso_one, extendPiIso_one]
  funext l
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- Affine pullback of a square matrix is invertible once its mapped determinant is. -/
theorem affinePullback_matrix_isIso (a : R →ₐ[k] S) (T : Matrix I I R)
    (h : IsUnit (T.map a).det) :
    IsIso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).map
      ((tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom T.toLin'))) := by
  let c := (LocalDensityMass.affineTildePullbackIso (CommRingCat.ofHom a.toRingHom)).app
      (ModuleCat.of R (I → R)) ≪≫ (tilde.functor (CommRingCat.of S)).mapIso (extendPiIso a I)
  have ht := (LocalDensityMass.affineTildePullbackIso (CommRingCat.ofHom a.toRingHom)).hom.naturality
    (ModuleCat.ofHom T.toLin')
  change (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).map
      ((tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom T.toLin')) ≫
      ((LocalDensityMass.affineTildePullbackIso (CommRingCat.ofHom a.toRingHom)).app
        (ModuleCat.of R (I → R))).hom = _ at ht
  simp only [Functor.comp_map] at ht
  have hm := congrArg (tilde.functor (CommRingCat.of S)).map (extendMatrix_triangle a T)
  simp only [Functor.map_comp] at hm
  have hs : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).map
      ((tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom T.toLin')) ≫ c.hom =
        c.hom ≫ (tilde.functor (CommRingCat.of S)).map (ModuleCat.ofHom (T.map a).toLin') :=
    wholeIso_comp_triangle _ _ _
      ((LocalDensityMass.affineTildePullbackIso (CommRingCat.ofHom a.toRingHom)).app _)
      ((tilde.functor (CommRingCat.of S)).mapIso (extendPiIso a I))
      ((LocalDensityMass.affineTildePullbackIso (CommRingCat.ofHom a.toRingHom)).app _)
      ((tilde.functor (CommRingCat.of S)).mapIso (extendPiIso a I)) ht hm

  have hh : IsIso ((tilde.functor (CommRingCat.of S)).map (ModuleCat.ofHom (T.map a).toLin')) := by
    change IsIso (((tilde.functor (CommRingCat.of S)).mapIso (matrixModuleIso (T.map a) h)).hom)
    infer_instance
  exact @wholeIso_endomorphism_of_square _ _ _ _ c _ _ hh hs

variable (R : Type u) [CommRing R] [Algebra k R] (b : Basis (I ⊕ J) k V)
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  (e : M ≅ graphSheaf (I := I) R)

/-- A supplied frame recovers the whole inclusion coefficient map. -/
def affineFrameCoefficients : (I → R) →ₗ[R] (R ⊗[k] V) :=
  (tilde.fullyFaithfulFunctor.preimage (e.inv ≫ i)).hom

theorem affineFrameCoefficients_map :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (affineFrameCoefficients R M i e)) =
      e.inv ≫ i := tilde.fullyFaithfulFunctor.map_preimage _

/-- Rectangular coefficient matrix in the same whole carrier basis. -/
def affineFrameMatrix : Matrix (I ⊕ J) I R :=
  LinearMap.toMatrix (Pi.basisFun R I) (b.baseChange R) (affineFrameCoefficients R M i e)

variable (r : carrierSheaf (k := k) (V := V) R ⟶ M) (hr : i ≫ r = 𝟙 M)

/-- The given splitting recovers a left inverse over the same coefficient ring. -/
def affineFrameRetraction : (R ⊗[k] V) →ₗ[R] (I → R) :=
  (tilde.fullyFaithfulFunctor.preimage (r ≫ e.hom)).hom

theorem affineFrameRetraction_map :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (affineFrameRetraction R M e r)) =
      r ≫ e.hom := tilde.fullyFaithfulFunctor.map_preimage _

include hr in
/-- The entire left-inverse triangle reflects to the exact coefficient maps. -/
theorem affineFrame_left_inverse :
    (affineFrameRetraction R M e r).comp (affineFrameCoefficients R M i e) = LinearMap.id := by
  have h : ModuleCat.ofHom (affineFrameCoefficients R M i e) ≫
      ModuleCat.ofHom (affineFrameRetraction R M e r) = 𝟙 (ModuleCat.of R (I → R)) := by
    apply (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).map_injective
    rw [Functor.map_comp, affineFrameCoefficients_map, affineFrameRetraction_map, (tilde.functor (CommRingCat.of R)).map_id]
    change (e.inv ≫ i) ≫ (r ≫ e.hom) = 𝟙 _
    rw [Category.assoc, ← Category.assoc i r, hr, Category.id_comp, e.inv_hom_id]
  exact congrArg ModuleCat.Hom.hom h

include hr in
/-- The splitting supplies the OLD rectangular matrix left inverse. -/
theorem affineFrameMatrix_left_inverse :
    LinearMap.toMatrix (b.baseChange R) (Pi.basisFun R I) (affineFrameRetraction R M e r) *
      affineFrameMatrix R b M i e = 1 := by
  rw [affineFrameMatrix, ← LinearMap.toMatrix_comp, affineFrame_left_inverse R M i e r hr,
    LinearMap.toMatrix_id]

/-- Base change retains the constant permutation of the same old basis. -/
theorem permutationBasis_baseChange (σ : Equiv.Perm (I ⊕ J)) :
    (permutationBasis b σ).baseChange R = (b.baseChange R).reindex σ.symm := by
  ext t
  simp only [permutationBasis, Basis.baseChange_apply, Basis.reindex_apply, Equiv.symm_symm]

/-- The selected square submatrix of the recovered whole coefficient map. -/
def affineFramePivotMatrix (σ : Equiv.Perm (I ⊕ J)) : Matrix I I R :=
  (affineFrameMatrix R b M i e).submatrix (fun l => σ (Sum.inl l)) id

/-- The old pivot retraction after the whole coefficient map is exactly the selected minor map. -/
theorem affineFramePivotMatrix_toLin (σ : Equiv.Perm (I ⊕ J)) :
    (scalarRetraction (permutationBasis b σ) R).comp (affineFrameCoefficients R M i e) =
      (affineFramePivotMatrix R b M i e σ).toLin' := by
  apply (Pi.basisFun R I).ext
  intro l
  funext t
  change ((permutationBasis b σ).baseChange R).equivFun
      (affineFrameCoefficients R M i e (Pi.basisFun R I l)) (Sum.inl t) =
    (affineFramePivotMatrix R b M i e σ).mulVec (Pi.basisFun R I l) t
  rw [permutationBasis_baseChange]
  simp only [Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_symm,
    Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    affineFramePivotMatrix, affineFrameMatrix, Matrix.submatrix_apply, id_eq,
    LinearMap.toMatrix_apply, Pi.basisFun_apply]

/-- The pivot map retains the supplied frame and coefficient minor. -/
theorem affineFrame_pivot_factor (σ : Equiv.Perm (I ⊕ J)) :
    i ≫ graphSheafRetraction (permutationBasis b σ) R = e.hom ≫
      (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.ofHom (affineFramePivotMatrix R b M i e σ).toLin') :=
  wholeIso_frame_factor (tilde.functor (CommRingCat.of R)) e i
    (ModuleCat.ofHom (affineFrameCoefficients R M i e))
    (ModuleCat.ofHom (scalarRetraction (permutationBasis b σ) R))
    (ModuleCat.ofHom (affineFramePivotMatrix R b M i e σ).toLin')
    (affineFrameCoefficients_map R M i e)
    (congrArg ModuleCat.ofHom (affineFramePivotMatrix_toLin R b M i e σ))


/-- Determinant of the selected coefficient pivot, on the same affine base. -/
def affineFrameMinor (σ : Equiv.Perm (I ⊕ J)) : R :=
  permutationMinor (affineFrameMatrix R b M i e) σ

/-- On ANY coefficient extension where that determinant is a unit, the exact old receiving pivot is Iso. -/
theorem affineFrame_test_pivot (a : R →ₐ[k] S) (σ : Equiv.Perm (I ⊕ J))
    (h : IsUnit ((affineFramePivotMatrix R b M i e σ).map a).det) :
    IsIso (affineFamilyTestInclusion (AffineEtaleReduction.affineMap a) M i ≫
      graphSheafRetraction (permutationBasis b σ) S) := by
  let f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R :=
    AffineEtaleReduction.affineMap a
  let F := Scheme.Modules.pullback f.left
  have ht := affineTestGraphIso_retraction f (permutationBasis b σ)
  have hm := affineFrame_pivot_factor R b M i e σ
  have hh : IsIso (F.map ((tilde.functor (CommRingCat.of R)).map
      (ModuleCat.ofHom (affineFramePivotMatrix R b M i e σ).toLin'))) :=
    affinePullback_matrix_isIso a _ h
  have hs := wholeIso_mapped_factor F e _ _ hm hh
  exact wholeIso_receiving_pivot F i (graphSheafRetraction (permutationBasis b σ) R)
    (affineTestCarrierIso (V := V) f) (affineTestGraphIso (I := I) f)
    (graphSheafRetraction (permutationBasis b σ) S) ht hs


/-- Each principal localization PROVES its old receiving pivot invertible. -/
theorem affineFrame_local_pivot (σ : Equiv.Perm (I ⊕ J)) :
    IsIso (affineFamilyTestInclusion
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineFrameMinor R b M i e σ)) M i ≫
      graphSheafRetraction (permutationBasis b σ) (Localization.Away (affineFrameMinor R b M i e σ))) := by
  apply affineFrame_test_pivot R b M i e
    (IsScalarTower.toAlgHom k R (Localization.Away (affineFrameMinor R b M i e σ))) σ
  change IsUnit ((affineFramePivotMatrix R b M i e σ).map
    (algebraMap R (Localization.Away (affineFrameMinor R b M i e σ)))).det
  have hd : algebraMap R (Localization.Away (affineFrameMinor R b M i e σ))
      (affineFrameMinor R b M i e σ) =
      ((affineFramePivotMatrix R b M i e σ).map
        (algebraMap R (Localization.Away (affineFrameMinor R b M i e σ)))).det :=
    (algebraMap R (Localization.Away (affineFrameMinor R b M i e σ))).map_det _
  rw [← hd]
  exact IsLocalization.Away.algebraMap_isUnit _

include hr in
/-- The splitting supplies unit ideal of the finite OLD coefficient minors. -/
theorem affineFrameMinorIdeal_eq_top :
    Ideal.span (Set.range (affineFrameMinor R b M i e)) = ⊤ :=
  permutationMinorIdeal_eq_top _ _ (affineFrameMatrix_left_inverse R b M i e r hr)

include hr in
/-- The finite principal localizations cover every point of the same affine base. -/
theorem affineFrameInclusion_cover (x : Spec (CommRingCat.of R)) :
    ∃ (σ : Equiv.Perm (I ⊕ J))
      (y : (AffineEtaleReduction.affine (A := k) (Localization.Away (affineFrameMinor R b M i e σ))).left),
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineFrameMinor R b M i e σ)).left y = x := by
  obtain ⟨σ,hσ⟩ := exists_permutationMinor_not_mem _ _
    (affineFrameMatrix_left_inverse R b M i e r hr) x
  have hx : x ∈ (PrimeSpectrum.basicOpen (affineFrameMinor R b M i e σ) : Set (PrimeSpectrum R)) := hσ
  rw [← RepresentationProjectiveCharts.localizationInclusion_range (k := k)] at hx
  exact ⟨σ,hx⟩

include hr in
/-- A finite affine OpenCover for this framed split family. -/
def affineFrameOpenCover : (Spec (CommRingCat.of R)).OpenCover := by
  letI : ∀ σ : Equiv.Perm (I ⊕ J), IsOpenImmersion
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineFrameMinor R b M i e σ)).left :=
    fun σ => RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _
  exact OpenAtlasCartesian.chartCover
    (fun σ : Equiv.Perm (I ⊕ J) => (AffineEtaleReduction.affine (A := k)
      (Localization.Away (affineFrameMinor R b M i e σ))).left)
    (fun σ => (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineFrameMinor R b M i e σ)).left)
    (affineFrameInclusion_cover R b M i e r hr)

/-- On EACH member of the cover, the exact old classifier presents the pulled family. -/
theorem affineFrame_local_classification (σ : Equiv.Perm (I ⊕ J)) :
    ∃! q : NaiveOrthogonal.affineTest (A := k) (Localization.Away (affineFrameMinor R b M i e σ)) ⟶ object k I J,
      AffineUniversalPresentation (Localization.Away (affineFrameMinor R b M i e σ))
        (permutationBasis b σ)
        ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
          (k := k) (affineFrameMinor R b M i e σ)).left).obj M)
        (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
          (k := k) (affineFrameMinor R b M i e σ)) M i) q :=
  (affineFamily_pivot_iff_universal _ _ _ _).mp (affineFrame_local_pivot R b M i e σ)

include hr in
/-- The cover has the finite permutation index, including empty blocks. -/
theorem affineFrameOpenCover_finite : Finite (affineFrameOpenCover R b M i e r hr).I₀ := by
  change Finite (Equiv.Perm (I ⊕ J))
  infer_instance

include hr in
/-- Every base point is covered by a principal affine test with its unique OLD universal classifier. -/
theorem affineFrame_cover_classification (x : Spec (CommRingCat.of R)) :
    ∃ (σ : Equiv.Perm (I ⊕ J))
      (y : (AffineEtaleReduction.affine (A := k) (Localization.Away (affineFrameMinor R b M i e σ))).left),
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineFrameMinor R b M i e σ)).left y = x ∧
      ∃! q : NaiveOrthogonal.affineTest (A := k) (Localization.Away (affineFrameMinor R b M i e σ)) ⟶ object k I J,
        AffineUniversalPresentation (Localization.Away (affineFrameMinor R b M i e σ))
          (permutationBasis b σ)
          ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
            (k := k) (affineFrameMinor R b M i e σ)).left).obj M)
          (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
            (k := k) (affineFrameMinor R b M i e σ)) M i) q := by
  obtain ⟨σ,y,hy⟩ := affineFrameInclusion_cover R b M i e r hr x
  exact ⟨σ,y,hy,affineFrame_local_classification R b M i e σ⟩

end LocalDensityMass.SubspaceGraphChart
