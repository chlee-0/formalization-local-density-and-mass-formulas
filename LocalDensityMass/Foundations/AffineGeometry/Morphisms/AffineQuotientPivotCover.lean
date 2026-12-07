import LocalDensityMass.Geometry.Kernel.Quotients.QuotientPivotKernel

/-! Finite quotient-coordinate pivot covers for affine framed split quotients. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (R : Type u) [CommRing R] [Algebra k R] (b : Basis (I ⊕ J) k V)
  (Q : (Spec (CommRingCat.of R)).Modules)
  (π : carrierSheaf (k := k) (V := V) R ⟶ Q) (d : Q ≅ quotientSheaf (J := J) R)

/-- The supplied entire quotient frame recovers the coefficient quotient map. -/
def affineQuotientCoefficients : (R ⊗[k] V) →ₗ[R] (J → R) :=
  (tilde.fullyFaithfulFunctor.preimage (π ≫ d.hom)).hom

theorem affineQuotientCoefficients_map :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (affineQuotientCoefficients R Q π d)) =
      π ≫ d.hom := tilde.fullyFaithfulFunctor.map_preimage _

/-- Literal quotient matrix, in the OLD carrier basis with the blocks interchanged. -/
def affineQuotientMatrix : Matrix J (J ⊕ I) R :=
  LinearMap.toMatrix ((flippedBasis b).baseChange R) (Pi.basisFun R J)
    (affineQuotientCoefficients R Q π d)

variable (s : Q ⟶ carrierSheaf (k := k) (V := V) R) (hs : s ≫ π = 𝟙 Q)

/-- The supplied right section is reflected to the same coefficient modules. -/
def affineQuotientSectionCoefficients : (J → R) →ₗ[R] (R ⊗[k] V) :=
  (tilde.fullyFaithfulFunctor.preimage (d.inv ≫ s)).hom

theorem affineQuotientSectionCoefficients_map :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (affineQuotientSectionCoefficients R Q d s)) =
      d.inv ≫ s := tilde.fullyFaithfulFunctor.map_preimage _

include hs in
/-- The supplied whole right inverse yields an exact coefficient right inverse. -/
theorem affineQuotient_right_inverse :
    (affineQuotientCoefficients R Q π d).comp (affineQuotientSectionCoefficients R Q d s) = LinearMap.id := by
  have h : ModuleCat.ofHom (affineQuotientSectionCoefficients R Q d s) ≫
      ModuleCat.ofHom (affineQuotientCoefficients R Q π d) = 𝟙 (ModuleCat.of R (J → R)) := by
    apply (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).map_injective
    rw [Functor.map_comp, affineQuotientSectionCoefficients_map, affineQuotientCoefficients_map,
      (tilde.functor (CommRingCat.of R)).map_id]
    change (d.inv ≫ s) ≫ (π ≫ d.hom) = 𝟙 _
    rw [Category.assoc, ← Category.assoc s π, hs, Category.id_comp, Iso.inv_hom_id]
  exact congrArg ModuleCat.Hom.hom h

include hs in
/-- Transpose is used ONLY for the OLD finite-minor left-inverse theorem. -/
theorem affineQuotientMatrix_transpose_left_inverse :
    (LinearMap.toMatrix (Pi.basisFun R J) ((flippedBasis b).baseChange R)
      (affineQuotientSectionCoefficients R Q d s)).transpose *
        (affineQuotientMatrix R b Q π d).transpose = 1 := by
  have h : affineQuotientMatrix R b Q π d *
      LinearMap.toMatrix (Pi.basisFun R J) ((flippedBasis b).baseChange R)
        (affineQuotientSectionCoefficients R Q d s) = 1 := by
    rw [affineQuotientMatrix, ← LinearMap.toMatrix_comp, affineQuotient_right_inverse R Q π d s hs,
      LinearMap.toMatrix_id]
  simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose h

/-- The receiving OLD basis puts the selected quotient coordinates in its RIGHT block. -/
def quotientPivotBasis (σ : Equiv.Perm (J ⊕ I)) : Basis (I ⊕ J) k V :=
  flippedBasis (permutationBasis (flippedBasis b) σ)

theorem quotientPivotBasis_right (σ : Equiv.Perm (J ⊕ I)) (t : J) :
    (quotientPivotBasis b σ).baseChange R (Sum.inr t) =
      ((flippedBasis b).baseChange R) (σ (Sum.inl t)) := by
  simp only [quotientPivotBasis, flippedBasis_baseChange, Basis.reindex_apply,
    Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr,
    permutationBasis_baseChange, Equiv.symm_symm]

/-- Literal selected quotient square; its transpose is the OLD selected row minor. -/
def affineQuotientPivotMatrix (σ : Equiv.Perm (J ⊕ I)) : Matrix J J R :=
  ((affineQuotientMatrix R b Q π d).transpose.submatrix (fun t => σ (Sum.inl t)) id).transpose

def affineQuotientMinor (σ : Equiv.Perm (J ⊕ I)) : R :=
  permutationMinor (affineQuotientMatrix R b Q π d).transpose σ

theorem affineQuotientPivotMatrix_det (σ : Equiv.Perm (J ⊕ I)) :
    (affineQuotientPivotMatrix R b Q π d σ).det = affineQuotientMinor R b Q π d σ :=
  Matrix.det_transpose _

include hs in
/-- Quotient splitting proves that its finite coordinate minors generate the unit ideal. -/
theorem affineQuotientMinorIdeal_eq_top :
    Ideal.span (Set.range (affineQuotientMinor R b Q π d)) = ⊤ :=
  permutationMinorIdeal_eq_top _ _ (affineQuotientMatrix_transpose_left_inverse R b Q π d s hs)

include hs in
/-- Every point of the same affine base lies in one of the quotient-minor principal opens. -/
theorem affineQuotientInclusion_cover (x : Spec (CommRingCat.of R)) :
    ∃ (σ : Equiv.Perm (J ⊕ I))
      (y : (AffineEtaleReduction.affine (A := k) (Localization.Away (affineQuotientMinor R b Q π d σ))).left),
      (RepresentationProjectiveCharts.localizationInclusion (k := k)
        (affineQuotientMinor R b Q π d σ)).left y = x := by
  obtain ⟨σ,hσ⟩ := exists_permutationMinor_not_mem _ _
    (affineQuotientMatrix_transpose_left_inverse R b Q π d s hs) x
  have hx : x ∈ (PrimeSpectrum.basicOpen (affineQuotientMinor R b Q π d σ) : Set (PrimeSpectrum R)) := hσ
  rw [← RepresentationProjectiveCharts.localizationInclusion_range (k := k)] at hx
  exact ⟨σ,hx⟩

include hs in
/-- A finite affine OpenCover of the base, not just pointwise rank data. -/
def affineQuotientOpenCover : (Spec (CommRingCat.of R)).OpenCover := by
  letI : ∀ σ : Equiv.Perm (J ⊕ I), IsOpenImmersion
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineQuotientMinor R b Q π d σ)).left :=
    fun σ => RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _
  exact OpenAtlasCartesian.chartCover
    (fun σ : Equiv.Perm (J ⊕ I) =>
      (AffineEtaleReduction.affine (A := k) (Localization.Away (affineQuotientMinor R b Q π d σ))).left)
    (fun σ => (RepresentationProjectiveCharts.localizationInclusion (k := k)
      (affineQuotientMinor R b Q π d σ)).left)
    (affineQuotientInclusion_cover R b Q π d s hs)

include hs in
theorem affineQuotientOpenCover_finite : Finite (affineQuotientOpenCover R b Q π d s hs).I₀ := by
  change Finite (Equiv.Perm (J ⊕ I))
  infer_instance

/-- The OLD right section sends a coordinate vector to its literal carrier basis vector. -/
theorem scalarComplement_single (t : J) :
    scalarComplement b R (Pi.single t 1) = (b.baseChange R) (Sum.inr t) := by
  apply (b.baseChange R).equivFun.injective
  change (b.baseChange R).equivFun
    ((b.baseChange R).equivFun.symm (Sum.elim (0 : I → R) (Pi.single t 1))) =
      (b.baseChange R).equivFun ((b.baseChange R) (Sum.inr t))
  rw [LinearEquiv.apply_symm_apply]
  funext z
  cases z with
  | inl l => simp [Basis.equivFun_apply, Basis.repr_self]
  | inr l => simp [Basis.equivFun_apply, Basis.repr_self, Pi.single_apply, Finsupp.single_apply, smul_eq_mul, eq_comm]

/-- The recovered quotient coefficient map on the selected OLD section is the exact square. -/
theorem affineQuotientPivotMatrix_toLin (σ : Equiv.Perm (J ⊕ I)) :
    (affineQuotientCoefficients R Q π d).comp (scalarComplement (quotientPivotBasis b σ) R) =
      (affineQuotientPivotMatrix R b Q π d σ).toLin' := by
  apply (Pi.basisFun R J).ext
  intro t
  funext l
  simp only [Pi.basisFun_apply]
  change affineQuotientCoefficients R Q π d (scalarComplement (quotientPivotBasis b σ) R (Pi.single t 1)) l =
    (affineQuotientPivotMatrix R b Q π d σ).mulVec (Pi.single t 1) l
  rw [scalarComplement_single, quotientPivotBasis_right]
  simp only [affineQuotientPivotMatrix, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, affineQuotientMatrix, LinearMap.toMatrix_apply,
    Pi.basisFun_repr]

/-- The selected entire quotient coordinate block retains the whole quotient frame. -/
theorem affineQuotient_pivot_factor (σ : Equiv.Perm (J ⊕ I)) :
    (graphSheafSection (quotientPivotBasis b σ) R ≫ π) ≫ d.hom =
      (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.ofHom (affineQuotientPivotMatrix R b Q π d σ).toLin') := by
  rw [Category.assoc, ← affineQuotientCoefficients_map]
  exact ((tilde.functor (CommRingCat.of R)).map_comp _ _).symm.trans
    (congrArg (fun f => (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom f))
      (affineQuotientPivotMatrix_toLin R b Q π d σ))

/-- The same old section is the zero-graph inclusion after interchanging the blocks. -/
theorem graphSheafInclusion_flipped_zero :
    graphSheafInclusion (flippedBasis b) R (0 : Matrix I J R) = graphSheafSection b R := by
  apply congrArg ((tilde.functor (CommRingCat.of R)).map)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ((flippedBasis b).baseChange R).equivFun.injective
  change ((flippedBasis b).baseChange R).equivFun
      (((flippedBasis b).baseChange R).equivFun.symm (embedding (0 : Matrix I J R) x)) =
    ((flippedBasis b).baseChange R).equivFun
      ((b.baseChange R).equivFun.symm (Sum.elim (0 : I → R) x))
  rw [LinearEquiv.apply_symm_apply, flippedBasis_baseChange]
  funext t
  cases t with
  | inl l =>
    change x l = (b.baseChange R).equivFun
      ((b.baseChange R).equivFun.symm (Sum.elim (0 : I → R) x)) (Sum.inr l)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  | inr l =>
    change (∑ j, (0 : R) * x j) = (b.baseChange R).equivFun
      ((b.baseChange R).equivFun.symm (Sum.elim (0 : I → R) x)) (Sum.inl l)
    rw [LinearEquiv.apply_symm_apply]
    simp only [zero_mul, Finset.sum_const_zero, Sum.elim_inl, Pi.zero_apply]

variable {S : Type u} [CommRing S] [Algebra k S]
  (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R)

/-- Affine test change retains the same whole right-coordinate section. -/
theorem affineTestGraphIso_section :
    (Scheme.Modules.pullback f.left).map (graphSheafSection b R) ≫
      (affineTestCarrierIso (V := V) f).hom = (affineTestGraphIso (I := J) f).hom ≫
        graphSheafSection b S := by
  have h := affineTestGraphIso_inclusion f (flippedBasis b)
    (point (NaiveOrthogonal.affineTest (A := k) R) (0 : Matrix I J _))
  have hR : (coordinates (point (NaiveOrthogonal.affineTest (A := k) R)
      (0 : Matrix I J _))).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R) = 0 := by
    ext l t
    simp only [point_coordinates, Matrix.map_apply, Matrix.zero_apply, map_zero]
  have hS : (coordinates (f ≫ point (NaiveOrthogonal.affineTest (A := k) R)
      (0 : Matrix I J _))).map (NaiveOrthogonal.affineGlobalEquiv (A := k) S) = 0 := by
    ext l t
    simp only [coordinates_precompose, point_coordinates, Matrix.map_apply, Matrix.zero_apply, map_zero]
  rw [hR,hS,graphSheafInclusion_flipped_zero,graphSheafInclusion_flipped_zero] at h
  exact h

/-- Pullback of the affine quotient through the same entire old carrier inverse. -/
def affineQuotientTestProjection : carrierSheaf (k := k) (V := V) S ⟶
    (Scheme.Modules.pullback f.left).obj Q :=
  (affineTestCarrierIso (V := V) f).inv ≫ (Scheme.Modules.pullback f.left).map π

/-- A functor and whole right endpoint Iso retain invertibility of the map. -/
theorem wholeIso_mapped_right_factor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M Q T : C} (e : Q ≅ T) (i : M ⟶ Q) (j : M ⟶ T)
    (h : i ≫ e.hom = j) (hj : IsIso (F.map j)) : IsIso (F.map i) := by
  letI := hj
  have hi : F.map i = F.map j ≫ (F.mapIso e).inv := by
    rw [← h, F.map_comp, Functor.mapIso_inv, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  rw [hi]
  infer_instance

/-- The same whole section square turns an invertible pulled block into the receiving block. -/
theorem wholeIso_receiving_quotientPivot {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {T E Q : C} (s : T ⟶ E) (p : E ⟶ Q)
    {T' E' : D} (a : F.obj T ≅ T') (c : F.obj E ≅ E') (s' : T' ⟶ E')
    (h : F.map s ≫ c.hom = a.hom ≫ s') (hp : IsIso (F.map (s ≫ p))) :
    IsIso (s' ≫ (c.inv ≫ F.map p)) := by
  letI := hp
  have hs : s' = a.inv ≫ F.map s ≫ c.hom := by
    rw [h, a.inv_hom_id_assoc]
  rw [hs, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp]
  infer_instance

/-- Any coefficient extension with unit selected quotient determinant has the receiving pivot. -/
theorem affineQuotient_test_pivot (a : R →ₐ[k] S) (σ : Equiv.Perm (J ⊕ I))
    (h : IsUnit ((affineQuotientPivotMatrix R b Q π d σ).map a).det) :
    IsIso (graphSheafSection (quotientPivotBasis b σ) S ≫
      affineQuotientTestProjection R Q π (AffineEtaleReduction.affineMap a)) := by
  let f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R :=
    AffineEtaleReduction.affineMap a
  have hm := affineQuotient_pivot_factor R b Q π d σ
  have hh := affinePullback_matrix_isIso a (affineQuotientPivotMatrix R b Q π d σ) h
  have hp := wholeIso_mapped_right_factor (Scheme.Modules.pullback f.left) d _ _ hm hh
  exact wholeIso_receiving_quotientPivot (Scheme.Modules.pullback f.left) _ π
    (affineTestGraphIso (I := J) f) (affineTestCarrierIso (V := V) f) _
    (affineTestGraphIso_section R (quotientPivotBasis b σ) f) hp

/-- EACH member of the principal cover proves the receiving quotient pivot. -/
theorem affineQuotient_local_pivot (σ : Equiv.Perm (J ⊕ I)) :
    IsIso (graphSheafSection (quotientPivotBasis b σ)
      (Localization.Away (affineQuotientMinor R b Q π d σ)) ≫
      affineQuotientTestProjection R Q π (RepresentationProjectiveCharts.localizationInclusion
        (k := k) (affineQuotientMinor R b Q π d σ))) := by
  apply affineQuotient_test_pivot R b Q π d
    (IsScalarTower.toAlgHom k R (Localization.Away (affineQuotientMinor R b Q π d σ))) σ
  change IsUnit ((affineQuotientPivotMatrix R b Q π d σ).map
    (algebraMap R (Localization.Away (affineQuotientMinor R b Q π d σ)))).det
  have hd : algebraMap R (Localization.Away (affineQuotientMinor R b Q π d σ))
      (affineQuotientMinor R b Q π d σ) =
      ((affineQuotientPivotMatrix R b Q π d σ).map
        (algebraMap R (Localization.Away (affineQuotientMinor R b Q π d σ)))).det :=
    (congrArg (algebraMap R (Localization.Away (affineQuotientMinor R b Q π d σ)))
      (affineQuotientPivotMatrix_det R b Q π d σ)).symm.trans
      ((algebraMap R (Localization.Away (affineQuotientMinor R b Q π d σ))).map_det
        (affineQuotientPivotMatrix R b Q π d σ))
  rw [← hd]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Normalize a whole kernel through the same entire carrier Iso. -/
def wholeKernel_carrier_transport {C : Type*} [Category C] [HasZeroMorphisms C]
    {M E Q D : C} (i : M ⟶ E) (p : E ⟶ Q) (hp : i ≫ p = 0)
    (hk : IsLimit (KernelFork.ofι i hp)) (c : E ≅ D)
    (hz : (i ≫ c.hom) ≫ (c.inv ≫ p) = 0) :
    IsLimit (KernelFork.ofι (i ≫ c.hom) hz) :=
  IsKernel.ofIso p hk (KernelFork.ofι (i ≫ c.hom) hz) c (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
    (by simp only [Iso.refl_hom, Category.id_comp, KernelFork.ι_ofι])

variable (M : (Spec (CommRingCat.of R)).Modules) (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  (hπ : i ≫ π = 0) (hk : IsLimit (KernelFork.ofι i hπ))

include hπ in
/-- The received direct affine zero square uses the literal OLD whole carrier. -/
theorem affineQuotientTest_zero :
    affineFamilyTestInclusion f M i ≫ affineQuotientTestProjection R Q π f = 0 :=
  wholeIso_normalized_zero _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback f.left) i π hπ)
    (affineTestCarrierIso (V := V) f)

include hk in
/-- OPEN pullback preserves the supplied whole kernel. No arbitrary-pullback premise. -/
def affineQuotientOpenKernel (hf : IsOpenImmersion f.left) :
    IsLimit (KernelFork.ofι (affineFamilyTestInclusion f M i) (affineQuotientTest_zero R Q π f M i hπ)) := by
  letI := hf
  let F : (Spec (CommRingCat.of R)).Modules ⥤ (Spec (CommRingCat.of S)).Modules :=
    Scheme.Modules.pullback f.left
  letI : F.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction f.left).isLeftAdjoint
  letI : F.PreservesZeroMorphisms := inferInstance
  letI : PreservesLimitsOfSize.{u,u} F := nativeOpenPullback_preservesLimits f.left
  exact wholeKernel_carrier_transport _ _
    (wholeFunctor_map_zero_square F i π hπ)
    (KernelFork.mapIsLimit (KernelFork.ofι i hπ) hk F)
    (affineTestCarrierIso (V := V) f) (affineQuotientTest_zero R Q π f M i hπ)

omit f in
include hk in
/-- EACH quotient-minor open derives the receiving SOURCE pivot from exactness. -/
theorem affineQuotient_local_source_pivot (σ : Equiv.Perm (J ⊕ I)) :
    IsIso (affineFamilyTestInclusion
      (RepresentationProjectiveCharts.localizationInclusion (k := k) (affineQuotientMinor R b Q π d σ)) M i ≫
      graphSheafRetraction (quotientPivotBasis b σ)
        (Localization.Away (affineQuotientMinor R b Q π d σ))) := by
  let f := RepresentationProjectiveCharts.localizationInclusion (k := k) (affineQuotientMinor R b Q π d σ)
  letI : IsOpenImmersion f.left := RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _
  letI := affineQuotient_local_pivot R b Q π d σ
  exact affineQuotientPivot_source_isIso (quotientPivotBasis b σ) _ _ _
    (affineQuotientTestProjection R Q π f) (affineQuotientTest_zero R Q π f M i hπ)
    (affineQuotientOpenKernel (R := R) (Q := Q) (π := π) (f := f)
      (M := M) (i := i) (hπ := hπ) (hk := hk)
      (hf := RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _))

omit f in
include hk in
/-- The same OLD unique chart presentation on EACH quotient-minor localization. -/
theorem affineQuotient_local_classification (σ : Equiv.Perm (J ⊕ I)) :
    ∃! q : NaiveOrthogonal.affineTest (A := k)
      (Localization.Away (affineQuotientMinor R b Q π d σ)) ⟶ object k I J,
      AffineUniversalPresentation (Localization.Away (affineQuotientMinor R b Q π d σ))
        (quotientPivotBasis b σ)
        ((Scheme.Modules.pullback (RepresentationProjectiveCharts.localizationInclusion
          (k := k) (affineQuotientMinor R b Q π d σ)).left).obj M)
        (affineFamilyTestInclusion (RepresentationProjectiveCharts.localizationInclusion
          (k := k) (affineQuotientMinor R b Q π d σ)) M i) q :=
  (affineFamily_pivot_iff_universal _ _ _ _).mp (affineQuotient_local_source_pivot R b Q π d M i hπ hk σ)

/-- An invertible whole coordinate projection supplies a frame and retraction. -/
theorem wholePivot_sourceFrame {C : Type*} [Category C] {M E G : C}
    (i : M ⟶ E) (r : E ⟶ G) (hp : IsIso (i ≫ r)) :
    ∃ e : M ≅ G, ∃ t : E ⟶ M, i ≫ t = 𝟙 M := by
  letI := hp
  exact ⟨asIso (i ≫ r),r ≫ inv (i ≫ r),by rw [← Category.assoc, IsIso.hom_inv_id]⟩

section CoordinateAlgebra
variable {X : Over (NaiveOrthogonal.Base (A := k))}
  (N : X.left.Modules) (j : N ⟶ nativeFamilyCarrier (V := V) X)
  {T : X.left.Modules} (p : nativeFamilyCarrier (V := V) X ⟶ T)
  (hp : j ≫ p = 0) (hK : IsLimit (KernelFork.ofι j hp))

/-- An affine OPEN restriction preserves the whole kernel and same old carrier. -/
def nativeAffineOpenKernel {A : CommAlgCat k} (a : NaiveOrthogonal.affineTest (A := k) A ⟶ X)
    (ha : IsOpenImmersion a.left) :
    IsLimit (KernelFork.ofι (nativeAffineFamilyInclusion a N j) (nativeAffineFamily_zero a N j p hp)) := by
  letI := ha
  let F : X.left.Modules ⥤ (Spec (CommRingCat.of A)).Modules := Scheme.Modules.pullback a.left
  letI : F.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction a.left).isLeftAdjoint
  letI : F.PreservesZeroMorphisms := inferInstance
  letI : PreservesLimitsOfSize.{u,u} F := nativeOpenPullback_preservesLimits a.left
  exact wholeKernel_carrier_transport _ _ (wholeFunctor_map_zero_square F j p hp)
    (KernelFork.mapIsLimit (KernelFork.ofι j hp) hK F) (nativeAffineCarrierIso (V := V) a)
    (nativeAffineFamily_zero a N j p hp)

include hK in
/-- Local quotient frames and EXPLICIT whole kernel give frames on every base. -/
theorem hasAffineQuotientFrames_sourceFrames (b : Basis (I ⊕ J) k V)
    (hQ : HasAffineQuotientFrames J X T p) : HasAffineSplitFrames I X N j := by
  intro x
  obtain ⟨A,a,ha,⟨z,hz⟩,d,s,hs⟩ := hQ x
  let pa := nativeAffineFamilyProjection a p
  let ia := nativeAffineFamilyInclusion a N j
  let Ma := (Scheme.Modules.pullback a.left).obj N
  let Qa := (Scheme.Modules.pullback a.left).obj T
  obtain ⟨σ,y,hy⟩ := affineQuotientInclusion_cover A b Qa pa d s hs z
  let f := RepresentationProjectiveCharts.localizationInclusion (k := k) (affineQuotientMinor A b Qa pa d σ)
  have hsour := affineQuotient_local_source_pivot A b Qa pa d Ma ia
    (nativeAffineFamily_zero a N j p hp) (nativeAffineOpenKernel N j p hp hK a ha) σ
  have hdirect := wholeIso_pivot_transport ((Scheme.Modules.pullbackComp f.left a.left).app N)
    (affineFamilyTestInclusion f Ma ia) (nativeAffineFamilyInclusion (f ≫ a) N j)
    (graphSheafRetraction (quotientPivotBasis b σ) _)
    (nativeAffineFamilyInclusion_comp a N j f) hsour
  obtain ⟨e,t,ht⟩ := wholePivot_sourceFrame _ _ hdirect
  refine ⟨CommAlgCat.of k (Localization.Away (affineQuotientMinor A b Qa pa d σ)),f ≫ a,?_,?_,e,t,ht⟩
  · exact @IsOpenImmersion.comp _ _ _ f.left a.left
      (RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _) ha
  · refine ⟨y,?_⟩
    change a.left (f.left y) = x
    rw [hy,hz]

variable (hc : IsColimit (CokernelCofork.ofπ p hp))

include hc in
/-- With supplied cokernel, frames are exactly quotient frames PLUS whole kernel. -/
theorem hasAffineSplitFrames_iff_quotientFrames_kernel (b : Basis (I ⊕ J) k V) :
    HasAffineSplitFrames I X N j ↔ HasAffineQuotientFrames J X T p ∧
      Nonempty (IsLimit (KernelFork.ofι j hp)) := by
  constructor
  · intro h
    exact ⟨hasAffineSplitFrames_quotientFrames N j p hp hc b h,
      ⟨hasAffineSplitFrames_kernel N j p hp hc b h⟩⟩
  · rintro ⟨hQ,⟨hK⟩⟩
    exact hasAffineQuotientFrames_sourceFrames N j p hp hK b hQ

include hc in
/-- Explicit Mono plus supplied cokernel suffices for the quotient-frame converse. -/
theorem hasAffineQuotientFrames_sourceFrames_of_mono [Mono j] (b : Basis (I ⊕ J) k V)
    (hQ : HasAffineQuotientFrames J X T p) : HasAffineSplitFrames I X N j :=
  hasAffineQuotientFrames_sourceFrames N j p hp
    (Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ p hp) hc) b hQ

include hc in
/-- The Mono/cokernel quotient-frame class agrees with the precise SOURCE class. -/
theorem hasAffineSplitFrames_iff_quotientFrames [Mono j] (b : Basis (I ⊕ J) k V) :
    HasAffineSplitFrames I X N j ↔ HasAffineQuotientFrames J X T p :=
  ⟨hasAffineSplitFrames_quotientFrames N j p hp hc b,
    hasAffineQuotientFrames_sourceFrames_of_mono N j p hp hc b⟩
include hc hK in
/-- Every receiving Scheme has quotient frames from quotient frames and exactness. -/
theorem hasAffineQuotientFrames_test_of_kernel (b : Basis (I ⊕ J) k V)
    (hQ : HasAffineQuotientFrames J X T p)
    {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X) :
    HasAffineQuotientFrames J Y ((Scheme.Modules.pullback f.left).obj T)
      (nativeFamilyTestProjection f p) :=
  hasAffineSplitFrames_test_quotientFrames N j p hp hc b
    (hasAffineQuotientFrames_sourceFrames N j p hp hK b hQ) f
end CoordinateAlgebra

end LocalDensityMass.SubspaceGraphChart
