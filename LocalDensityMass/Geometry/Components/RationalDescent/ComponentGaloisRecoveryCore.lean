import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupIso
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisSupportCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentInvariantAlgebraCore

/-! Whole scalar recovery for same component invariant algebras.
Finite normal-field action and invariant sums give surjectivity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Finite-field class permutation retains the inverse convention. -/
def finiteClassEquiv (σ : normalField (K := K) E ≃ₐ[k] normalField (K := K) E) :
    Labels (K := K) E ≃ Labels (K := K) E := (finiteRepresentation (K := K) E σ.symm).toEquiv

omit [PerfectField k] in
theorem finiteClassEquiv_restrict (σ : K ≃ₐ[k] K) (c : Labels (K := K) E) :
    finiteClassEquiv (K := K) E (restriction (K := K) E σ) c = componentMulEquiv E σ c := by
  change finiteRepresentation (K := K) E (restriction (K := K) E σ).symm c = _
  have hi : (restriction (K := K) E σ).symm = restriction (K := K) E σ.symm := (map_inv _ σ).symm
  rw [hi,finiteRepresentation_restrict]
  rfl

omit [PerfectField k] in
theorem finiteClassEquiv_one : finiteClassEquiv (K := K) E 1 = Equiv.refl _ := by
  ext c
  change finiteRepresentation (K := K) E 1 c = c
  rw [map_one]
  rfl

omit [PerfectField k] in
theorem finiteClassEquiv_mul (σ τ : normalField (K := K) E ≃ₐ[k] normalField (K := K) E)
    (c : Labels (K := K) E) :
    finiteClassEquiv (K := K) E (σ*τ) c = finiteClassEquiv (K := K) E τ (finiteClassEquiv (K := K) E σ c) := by
  change finiteRepresentation (K := K) E (σ*τ)⁻¹ c = finiteRepresentation (K := K) E τ⁻¹ (finiteRepresentation (K := K) E σ⁻¹ c)
  rw [mul_inv_rev,map_mul]
  rfl

/-- Finite semilinear representation, with entire coefficient laws. -/
def finiteFunctionRepresentation : (normalField (K := K) E ≃ₐ[k] normalField (K := K) E) →*
    ((Labels (K := K) E → normalField (K := K) E) ≃ₐ[k] (Labels (K := K) E → normalField (K := K) E)) where
  toFun σ := SemilinearFunctions.scalarEquiv σ (finiteClassEquiv (K := K) E σ)
  map_one' := by
    apply AlgEquiv.ext
    intro f
    funext c
    change f (finiteClassEquiv (K := K) E 1 c) = f c
    rw [finiteClassEquiv_one]
    rfl
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro f
    funext c
    change σ (τ (f (finiteClassEquiv (K := K) E (σ*τ) c))) =
      σ (τ (f (finiteClassEquiv (K := K) E τ (finiteClassEquiv (K := K) E σ c))))
    rw [finiteClassEquiv_mul]

omit [PerfectField k] in
theorem finiteFunctionRepresentation_coeff (σ : normalField (K := K) E ≃ₐ[k] normalField (K := K) E)
    (a : normalField (K := K) E) :
    finiteFunctionRepresentation (K := K) E σ (algebraMap (normalField (K := K) E) (Labels (K := K) E → normalField (K := K) E) a) =
      algebraMap (normalField (K := K) E) _ (σ a) := by funext c; rfl

/-- Entire inclusion of normal-field functions. -/
def normalInclude : (Labels (K := K) E → normalField (K := K) E) →ₐ[k] (Labels (K := K) E → K) where
  toFun f c := (f c : K)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

omit [PerfectField k] in
/-- All coefficients of the finite action equal the closure action. -/
theorem normalInclude_scalar (σ : K ≃ₐ[k] K) (f : Labels (K := K) E → normalField (K := K) E) :
    normalInclude (K := K) E (finiteFunctionRepresentation (K := K) E (restriction (K := K) E σ) f) =
      functionRepresentation E σ (normalInclude (K := K) E f) := by
  funext c
  change (((restriction (K := K) E σ) (f (finiteClassEquiv (K := K) E (restriction (K := K) E σ) c))) : K) = _
  rw [finiteClassEquiv_restrict]
  exact AlgEquiv.restrictNormalHom_apply (normalField (K := K) E) σ _

/-- Every finite-action invariant is an invariant. -/
def normalInvariant (f : Labels (K := K) E → normalField (K := K) E)
    (hf : ∀ σ, finiteFunctionRepresentation (K := K) E σ f = f) : invariantAlgebra (K := K) E := by
  refine ⟨normalInclude (K := K) E f,?_⟩
  intro σ
  change functionRepresentation E σ (normalInclude (K := K) E f) = normalInclude (K := K) E f
  rw [← normalInclude_scalar,hf]

/-- Same scalar-extension map as the earlier injective formulation. -/
abbrev scalarMap : K ⊗[k] invariantAlgebra (K := K) E →ₐ[K] (Labels (K := K) E → K) :=
  SemilinearFunctions.invariantScalarMap (fun σ : K ≃ₐ[k] K => (componentMulEquiv E σ).toEquiv)

omit [PerfectField k] [Algebra.IsAlgebraic k K] in
theorem scalarMap_tmul (a : K) (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    scalarMap (K := K) E (a ⊗ₜ[k] f) c = a * f.val c := rfl

omit [PerfectField k] in
/-- Finite semilinear sums lift every normal-field function. -/
theorem scalarMap_normal (v : Labels (K := K) E → normalField (K := K) E) :
    ∃ x, scalarMap (K := K) E x = normalInclude (K := K) E v := by
  obtain ⟨I,hI,d,w,hw,heq⟩ := FiniteSemilinear.exists_invariant_decomposition
    (finiteFunctionRepresentation (K := K) E) (finiteFunctionRepresentation_coeff E) v
  letI := hI
  let b (i : I) := normalInvariant (K := K) E (w i) (hw i)
  refine ⟨∑ i, (d i : K) ⊗ₜ[k] b i,?_⟩
  rw [map_sum]
  have h := congrArg (normalInclude (K := K) E) heq
  rw [map_sum] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  funext c
  rfl

omit [PerfectField k] in
/-- Normal field/action derive SURJECTIVITY of the entire old scalar map,
including all characteristic functions and all arbitrary closure coefficients. -/
theorem scalarMap_surjective : Function.Surjective (scalarMap (K := K) E) := by
  classical
  have hs (c : Labels (K := K) E) : ∃ x, scalarMap (K := K) E x =
      Pi.single (M := fun _ : Labels (K := K) E => K) c 1 := by
    obtain ⟨x,hx⟩ := scalarMap_normal E
      (Pi.single (M := fun _ : Labels (K := K) E => normalField (K := K) E) c 1)
    refine ⟨x,hx.trans ?_⟩
    funext d
    change ((Pi.single (M := fun _ : Labels (K := K) E => normalField (K := K) E) c 1 d) : K) =
      Pi.single (M := fun _ : Labels (K := K) E => K) c 1 d
    by_cases h : c = d
    · subst d; simp
    · simp [h]
  choose x hx using hs
  intro f
  refine ⟨∑ c, f c • x c,?_⟩
  rw [map_sum]
  simp only [map_smul,hx]
  funext d
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

/-- K-algebra recovery, through same invariant algebra and map. -/
def scalarRecoveryEquiv : K ⊗[k] invariantAlgebra (K := K) E ≃ₐ[K] (Labels (K := K) E → K) :=
  AlgEquiv.ofBijective (scalarMap (K := K) E) ⟨SemilinearFunctions.invariantScalarMap_injective _,scalarMap_surjective E⟩

theorem scalarRecoveryEquiv_tmul (a : K) (f : invariantAlgebra (K := K) E) (c : Labels (K := K) E) :
    scalarRecoveryEquiv (K := K) E (a ⊗ₜ[k] f) c = a * f.val c := rfl

/-- Inverse retains each entire invariant function. -/
theorem scalarRecoveryEquiv_symm_invariant (f : invariantAlgebra (K := K) E) :
    (scalarRecoveryEquiv (K := K) E).symm f.val = 1 ⊗ₜ[k] f := by
  apply (scalarRecoveryEquiv (K := K) E).injective
  rw [AlgEquiv.apply_symm_apply]
  funext c
  change f.val c = 1 * f.val c
  rw [one_mul]

/-- The field pullback of same k-candidate is isomorphic to its old geometric component scheme. Target group descent is not asserted here. -/
def geometricRecoveryIso : GeometricComponentModel.target (fibre (K := K) E) ≅
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj
      (invariantScheme (K := K) E) :=
  (ComponentAffine.algebraIso (scalarRecoveryEquiv (K := K) E)).trans
    (LeftTensorGroup.iso (k := k) (invariantAlgebra (K := K) E) K).symm

/-- The entire candidate projection retains every invariant coefficient. -/
theorem geometricRecoveryIso_fst : (geometricRecoveryIso (K := K) E).hom.left ≫
    CategoryTheory.Limits.pullback.fst (invariantScheme (K := K) E).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
        Spec.map (CommRingCat.ofHom (invariantAlgebra (K := K) E).val.toRingHom) := by
  change (Spec.map (CommRingCat.ofHom (scalarRecoveryEquiv (K := K) E).toRingHom) ≫
    (LeftTensorGroup.iso (k := k) (invariantAlgebra (K := K) E) K).inv.left) ≫
      CategoryTheory.Limits.pullback.fst
        (AffineEtaleReduction.affine (A := k) (invariantAlgebra (K := K) E)).hom
        (GroupFiberNeighborhood.scalarBaseMap (A := k) K) = _
  rw [Category.assoc,LeftTensorGroup.iso_inv_fst,← Spec.map_comp]
  congr 1
  ext f
  rename_i c
  change scalarRecoveryEquiv (K := K) E (1 ⊗ₜ[k] f) c = f.val c
  rw [scalarRecoveryEquiv_tmul,one_mul]

/-- The true field projection is the K structure map. -/
theorem geometricRecoveryIso_snd : (geometricRecoveryIso (K := K) E).hom.left ≫
    CategoryTheory.Limits.pullback.snd (invariantScheme (K := K) E).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := k) K) =
        (GeometricComponentModel.target (fibre (K := K) E)).hom :=
  (geometricRecoveryIso E).hom.w

end LocalDensityMass.ComponentGalois
