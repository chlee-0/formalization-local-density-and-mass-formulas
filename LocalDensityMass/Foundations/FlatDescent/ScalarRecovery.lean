import LocalDensityMass.Foundations.FlatDescent.FiniteSemilinearDescent

/-! Scalar recovery for same component invariants. Finite normal-field
representation supplies all finite semilinear maps. No descent certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same finite normal-field representation on old geometric component classes,
with the inverse convention of the retained scalar permutation. -/
def finiteComponentClassEquiv (m : ℕ)
    (σ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    L.geometricComponents D m ≃ L.geometricComponents D m := by
  letI := L.geometricGroupObject D m
  let e := L.componentClassesEquiv D m
  exact (e.symm.trans (L.finiteGaloisComponentRepresentation D m σ.symm).toEquiv).trans e

/-- Every restricted scalar permutation retains same old component values. -/
theorem finiteComponentClassEquiv_restrict (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m) :
    L.finiteComponentClassEquiv D m (L.componentScalarRestriction D m σ) c =
      L.scalarComponentEquiv D m σ c := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  change L.componentClassesEquiv D m
    (L.finiteGaloisComponentRepresentation D m
      (L.componentScalarRestriction D m σ).symm
      ((L.componentClassesEquiv D m).symm c)) = _
  have hi : (L.componentScalarRestriction D m σ).symm =
      L.componentScalarRestriction D m σ.symm := (map_inv _ σ).symm
  rw [hi, finiteGaloisComponentRepresentation_apply]
  change L.componentClassesEquiv D m
    (L.scalarComponentGroupEquiv D m σ
      ((L.componentClassesEquiv D m).symm c)) = _
  rw [scalarComponentGroupEquiv_classes, Equiv.apply_symm_apply]

/-- Literal finite-field identity permutation. -/
theorem finiteComponentClassEquiv_one (m : ℕ) :
    L.finiteComponentClassEquiv D m 1 = Equiv.refl _ := by
  letI := L.geometricGroupObject D m
  apply Equiv.ext
  intro c
  change (L.componentClassesEquiv D m)
    (L.finiteGaloisComponentRepresentation D m 1
      ((L.componentClassesEquiv D m).symm c)) = c
  rw [map_one]
  exact (L.componentClassesEquiv D m).apply_symm_apply c

/-- Entire contravariant class composition from finite group law. -/
theorem finiteComponentClassEquiv_mul (m : ℕ)
    (σ τ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (c : L.geometricComponents D m) :
    L.finiteComponentClassEquiv D m (σ * τ) c =
      L.finiteComponentClassEquiv D m τ (L.finiteComponentClassEquiv D m σ c) := by
  letI := L.geometricGroupObject D m
  change (L.componentClassesEquiv D m)
    (L.finiteGaloisComponentRepresentation D m (σ * τ)⁻¹
      ((L.componentClassesEquiv D m).symm c)) =
    (L.componentClassesEquiv D m)
      (L.finiteGaloisComponentRepresentation D m τ⁻¹
        ((L.componentClassesEquiv D m).symm
          ((L.componentClassesEquiv D m)
            (L.finiteGaloisComponentRepresentation D m σ⁻¹
              ((L.componentClassesEquiv D m).symm c)))))
  rw [mul_inv_rev, map_mul, Equiv.symm_apply_apply]
  rfl

/-- Finite semilinear κ-algebra representation on normal-field-valued
component functions. -/
def finiteComponentFunctionRepresentation (m : ℕ) :
    (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) →*
      ((L.geometricComponents D m → L.componentNormalField D m) ≃ₐ[κ]
        (L.geometricComponents D m → L.componentNormalField D m)) where
  toFun σ := SemilinearFunctions.scalarEquiv σ (L.finiteComponentClassEquiv D m σ)
  map_one' := by
    apply AlgEquiv.ext
    intro f
    funext c
    change f (L.finiteComponentClassEquiv D m 1 c) = f c
    rw [finiteComponentClassEquiv_one]; rfl
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro f
    funext c
    change σ (τ (f (L.finiteComponentClassEquiv D m (σ * τ) c))) =
      σ (τ (f (L.finiteComponentClassEquiv D m τ
        (L.finiteComponentClassEquiv D m σ c))))
    rw [finiteComponentClassEquiv_mul]

/-- ALL finite semilinear coefficients are the genuine scalar values. -/
theorem finiteComponentFunctionRepresentation_coeff (m : ℕ)
    (σ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (a : L.componentNormalField D m) :
    L.finiteComponentFunctionRepresentation D m σ
      (algebraMap (L.componentNormalField D m)
        (L.geometricComponents D m → L.componentNormalField D m) a) =
      algebraMap (L.componentNormalField D m) _ (σ a) := by
  funext c
  rfl

/-- Finite normal-field functions include into same split functions. -/
def normalComponentFunctionMap (m : ℕ) :
    (L.geometricComponents D m → L.componentNormalField D m) →ₐ[κ]
      L.splitComponentAlgebra D m where
  toFun f c := (f c : AlgebraicClosure κ)
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- Entire restricted finite-function action equals the retained closure action
on every coordinate, not just a characteristic function. -/
theorem normalComponentFunctionMap_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (f : L.geometricComponents D m → L.componentNormalField D m) :
    L.normalComponentFunctionMap D m
      (L.finiteComponentFunctionRepresentation D m
        (L.componentScalarRestriction D m σ) f) =
      L.splitComponentScalarEquiv D m σ (L.normalComponentFunctionMap D m f) := by
  letI := L.componentNormalField_normal D m
  funext c
  change (((L.componentScalarRestriction D m σ)
    (f (L.finiteComponentClassEquiv D m
      (L.componentScalarRestriction D m σ) c))) : AlgebraicClosure κ) = _
  rw [finiteComponentClassEquiv_restrict]
  exact AlgEquiv.restrictNormalHom_apply (L.componentNormalField D m) σ _

/-- Any finite-action invariant gives a constructed invariant
function with its entire values retained. -/
def normalInvariantComponentFunction (m : ℕ)
    (f : L.geometricComponents D m → L.componentNormalField D m)
    (hf : ∀ σ, L.finiteComponentFunctionRepresentation D m σ f = f) :
    L.invariantComponentAlgebra D m := by
  refine ⟨L.normalComponentFunctionMap D m f, ?_⟩
  intro σ
  rw [← normalComponentFunctionMap_scalar, hf]

/-- Scalar-extension recovery map, with invariant
subalgebra inclusion on the second tensor factor. -/
def invariantScalarExtensionMap (m : ℕ) :
    AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      L.splitComponentAlgebra D m :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (AlgebraicClosure κ) (L.splitComponentAlgebra D m))
    (L.invariantComponentAlgebra D m).val (fun _ _ => Commute.all _ _)

/-- Every pure tensor retains its scalar and invariant coefficient. -/
theorem invariantScalarExtensionMap_tmul (m : ℕ) (a : AlgebraicClosure κ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    L.invariantScalarExtensionMap D m (a ⊗ₜ[κ] f) c = a * f.val c := rfl

/-- Constructed finite invariant sums lift every normal-field-valued
component function through the recovery map. -/
theorem invariantScalarExtensionMap_normal (m : ℕ)
    (v : L.geometricComponents D m → L.componentNormalField D m) :
    ∃ x, L.invariantScalarExtensionMap D m x =
      L.normalComponentFunctionMap D m v := by
  letI := L.componentNormalField_finiteDimensional D m
  obtain ⟨I, hI, d, w, hw, heq⟩ := FiniteSemilinear.exists_invariant_decomposition
    (L.finiteComponentFunctionRepresentation D m)
    (L.finiteComponentFunctionRepresentation_coeff D m) v
  letI := hI
  let b (i : I) := L.normalInvariantComponentFunction D m (w i) (hw i)
  refine ⟨∑ i, (d i : AlgebraicClosure κ) ⊗ₜ[κ] b i, ?_⟩
  rw [map_sum]
  have h := congrArg (L.normalComponentFunctionMap D m) heq
  rw [map_sum] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  funext c
  rfl

/-- Entire split algebra is recovered surjectively, including every
component characteristic function and arbitrary K-valued coefficients. -/
theorem invariantScalarExtensionMap_surjective (m : ℕ) :
    Function.Surjective (L.invariantScalarExtensionMap D m) := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  have hsingle (c : L.geometricComponents D m) :
      ∃ x, L.invariantScalarExtensionMap D m x =
        Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ) c 1 := by
    obtain ⟨x, hx⟩ := L.invariantScalarExtensionMap_normal D m
      (Pi.single (M := fun _ : L.geometricComponents D m => L.componentNormalField D m) c 1)
    refine ⟨x, hx.trans ?_⟩
    funext d
    change ((Pi.single (M := fun _ : L.geometricComponents D m => L.componentNormalField D m) c 1 d) : AlgebraicClosure κ) =
      Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ) c 1 d
    by_cases hd : c = d
    · subst d; simp
    · simp [hd]
  choose x hx using hsingle
  intro f
  refine ⟨∑ c, f c • x c, ?_⟩
  rw [map_sum]
  simp only [map_smul, hx]
  funext d
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

/-- No additional tensor relations arise: a κ-basis of invariants
remains K-independent, and its scalar-extension basis detects the kernel. -/
theorem invariantScalarExtensionMap_injective (m : ℕ) :
    Function.Injective (L.invariantScalarExtensionMap D m) := by
  classical
  letI := L.invariantComponentAlgebra_finiteDimensional D m
  let b := Module.Free.chooseBasis κ (L.invariantComponentAlgebra D m)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex κ (L.invariantComponentAlgebra D m))
  let bK := b.baseChange (AlgebraicClosure κ)
  have hli : LinearIndependent (AlgebraicClosure κ) (fun i => (b i).val) :=
    SemilinearFunctions.invariant_linearIndependent
      (L.scalarComponentEquiv D m) b b.linearIndependent
  have hmapb (i : Module.Free.ChooseBasisIndex κ (L.invariantComponentAlgebra D m)) :
      L.invariantScalarExtensionMap D m (bK i) = (b i).val := by
    funext c
    change L.invariantScalarExtensionMap D m
      ((b.baseChange (AlgebraicClosure κ)) i) c = (b i).val c
    rw [Module.Basis.baseChange_apply, invariantScalarExtensionMap_tmul, one_mul]
  apply (injective_iff_map_eq_zero (L.invariantScalarExtensionMap D m)).mpr
  intro x hx
  have h := congrArg (L.invariantScalarExtensionMap D m) (bK.sum_repr x)
  rw [map_sum] at h
  simp only [map_smul, hmapb, hx] at h
  have hc := Fintype.linearIndependent_iff.mp hli (fun i => bK.repr x i) h
  apply bK.repr.injective
  apply Finsupp.ext
  intro i
  exact (hc i).trans (congrArg (fun z => z i) bK.repr.map_zero).symm

/-- K-algebra recovery equivalence with same forward tensor map. -/
def invariantScalarExtensionEquiv (m : ℕ) :
    AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m ≃ₐ[AlgebraicClosure κ]
      L.splitComponentAlgebra D m :=
  AlgEquiv.ofBijective (L.invariantScalarExtensionMap D m)
    ⟨L.invariantScalarExtensionMap_injective D m,
      L.invariantScalarExtensionMap_surjective D m⟩

/-- Every recovered tensor uses same forward map. -/
theorem invariantScalarExtensionEquiv_apply (m : ℕ)
    (x : AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m) :
    L.invariantScalarExtensionEquiv D m x = L.invariantScalarExtensionMap D m x := rfl

/-- All forward coefficient values retain the pure tensor law. -/
theorem invariantScalarExtensionEquiv_tmul (m : ℕ) (a : AlgebraicClosure κ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    L.invariantScalarExtensionEquiv D m (a ⊗ₜ[κ] f) c = a * f.val c :=
  L.invariantScalarExtensionMap_tmul D m a f c

/-- The inverse recovers every invariant function as 1 tensor f. -/
theorem invariantScalarExtensionEquiv_symm_invariant (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    (L.invariantScalarExtensionEquiv D m).symm f.val = 1 ⊗ₜ[κ] f := by
  apply (L.invariantScalarExtensionEquiv D m).injective
  rw [AlgEquiv.apply_symm_apply]
  funext c
  rw [invariantScalarExtensionEquiv_tmul, one_mul]

/-- Scalar extension of the invariant coordinate map into the
same tensor source ring. -/
def invariantCoordinateScalarExtension (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      L.geometricComponentRing D m := by
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_kappaTower D m
  exact Algebra.TensorProduct.lift
    (Algebra.ofId (AlgebraicClosure κ) (L.geometricComponentRing D m))
    ((L.invariantGeometricAlgebra D m).val.comp
      (L.invariantComponentCoordinateMap D m)) (fun _ _ => Commute.all _ _)

/-- Entire recovery square retains the coordinate map on all tensors. -/
theorem invariantCoordinateScalarExtension_square (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    (L.splitComponentCoordinateMap D m).comp (L.invariantScalarExtensionMap D m) =
      L.invariantCoordinateScalarExtension D m := by
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_kappaTower D m
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a f =>
    change L.splitComponentCoordinateMap D m
      (L.invariantScalarExtensionMap D m (a ⊗ₜ[κ] f)) = _
    have hp : L.invariantScalarExtensionMap D m (a ⊗ₜ[κ] f) = a • f.val := by
      funext c; exact L.invariantScalarExtensionMap_tmul D m a f c
    rw [hp, map_smul]
    rw [Algebra.smul_def]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Entire extended invariant coordinate map is injective in same tensor source. -/
theorem invariantCoordinateScalarExtension_injective (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    Function.Injective (L.invariantCoordinateScalarExtension D m) := by
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  rw [← invariantCoordinateScalarExtension_square]
  exact (L.splitComponentCoordinateMap_injective D m).comp
    (L.invariantScalarExtensionMap_injective D m)

/-- Geometric pullback of the constructed κ invariant target. -/
def invariantComponentGeometricScheme (m : ℕ) : Scheme :=
  Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))))
    (L.invariantComponentProjection D m)

/-- True geometric target isomorphism induced by same recovery equivalence and
tensor Spec pullback, with no scalar-recovery/model certificate. -/
def invariantTargetGeometricIso (m : ℕ) :
    L.splitComponentScheme D m ≅ L.invariantComponentGeometricScheme D m :=
  (Scheme.Spec.mapIso (L.invariantScalarExtensionEquiv D m).toRingEquiv.toCommRingCatIso.op).trans
    (pullbackSpecIso κ (AlgebraicClosure κ) (L.invariantComponentAlgebra D m)).symm

/-- Entire first projection of geometric recovery is same K structure. -/
theorem invariantTargetGeometricIso_fst (m : ℕ) :
    (L.invariantTargetGeometricIso D m).hom ≫ Limits.pullback.fst _ _ =
      L.splitComponentProjection D m := by
  have h : (L.invariantScalarExtensionEquiv D m).toRingHom.comp
      (algebraMap (AlgebraicClosure κ)
        (AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m)) =
      algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m) := by
    apply RingHom.ext
    intro a
    funext c
    change L.invariantScalarExtensionEquiv D m (a ⊗ₜ[κ] 1) c = a
    rw [invariantScalarExtensionEquiv_tmul]
    exact mul_one a
  let R := L.invariantComponentAlgebra D m
  let e := L.invariantScalarExtensionEquiv D m
  let er : CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) ⟶
      CommRingCat.of (L.splitComponentAlgebra D m) := CommRingCat.ofHom e.toRingHom
  let a := Spec.map er
  let i := pullbackSpecIso κ (AlgebraicClosure κ) R
  let p := Limits.pullback.fst (Spec.map (CommRingCat.ofHom
    (algebraMap κ (AlgebraicClosure κ)))) (L.invariantComponentProjection D m)
  let ir : CommRingCat.of (AlgebraicClosure κ) ⟶ CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) :=
    CommRingCat.ofHom (algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] R))
  have hi : i.inv ≫ p = Spec.map ir :=
    pullbackSpecIso_inv_fst κ (AlgebraicClosure κ) R
  have hr : ir ≫ er = CommRingCat.ofHom (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m)) :=
    congrArg CommRingCat.ofHom h
  have ha : a ≫ Spec.map ir = Spec.map (CommRingCat.ofHom
      (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m))) :=
    (Spec.map_comp ir er).symm.trans (congrArg (fun f => Spec.map f) hr)
  exact (Category.assoc a i.inv p).trans
    ((congrArg (fun f => a ≫ f) hi).trans ha)

/-- Entire second projection retains every invariant function. -/
theorem invariantTargetGeometricIso_snd (m : ℕ) :
    (L.invariantTargetGeometricIso D m).hom ≫ Limits.pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (L.invariantComponentAlgebra D m).val.toRingHom) := by
  have h : (L.invariantScalarExtensionEquiv D m).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := κ) (A := AlgebraicClosure κ)
        (B := L.invariantComponentAlgebra D m)).toRingHom =
      (L.invariantComponentAlgebra D m).val.toRingHom := by
    apply RingHom.ext
    intro f
    funext c
    change L.invariantScalarExtensionEquiv D m (1 ⊗ₜ[κ] f) c = f.val c
    rw [invariantScalarExtensionEquiv_tmul, one_mul]
  let R := L.invariantComponentAlgebra D m
  let e := L.invariantScalarExtensionEquiv D m
  let er : CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) ⟶
      CommRingCat.of (L.splitComponentAlgebra D m) := CommRingCat.ofHom e.toRingHom
  let a := Spec.map er
  let i := pullbackSpecIso κ (AlgebraicClosure κ) R
  let p := Limits.pullback.snd (Spec.map (CommRingCat.ofHom
    (algebraMap κ (AlgebraicClosure κ)))) (L.invariantComponentProjection D m)
  let ir : CommRingCat.of R ⟶ CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) :=
    CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := κ) (A := AlgebraicClosure κ) (B := R)).toRingHom)
  have hi : i.inv ≫ p = Spec.map ir :=
    pullbackSpecIso_inv_snd κ (AlgebraicClosure κ) R
  have hr : ir ≫ er = CommRingCat.ofHom ((L.invariantComponentAlgebra D m).val.toRingHom) :=
    congrArg CommRingCat.ofHom h
  have ha : a ≫ Spec.map ir = Spec.map (CommRingCat.ofHom
      ((L.invariantComponentAlgebra D m).val.toRingHom)) :=
    (Spec.map_comp ir er).symm.trans (congrArg (fun f => Spec.map f) hr)
  exact (Category.assoc a i.inv p).trans
    ((congrArg (fun f => a ≫ f) hi).trans ha)

end LocalDensityMass.BasedLattice
