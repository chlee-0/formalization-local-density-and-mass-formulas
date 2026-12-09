import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopkinsLevitzki

/-! Finite coordinate subcomodules from the entire coalgebra law. Slices use
ALL linear functionals, not only field-valued algebra points. -/
noncomputable section
open scoped TensorProduct
universe u
namespace LocalDensityMass.FiniteCoordinateSubcomodule
variable {k : Type u} [Field k]
variable {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

variable {R : Type u} [AddCommGroup R] [Module k R]

/-- The literal tensor image of the inclusion V -> R. -/
def tensorImage (V : Submodule k R) : Submodule k (R ⊗[k] R) :=
  LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : R →ₗ[k] R))

theorem tmul_mem_tensorImage (V : Submodule k R) {x : R} (hx : x ∈ V) (y : R) :
    x ⊗ₜ[k] y ∈ tensorImage V :=
  ⟨(⟨x,hx⟩ : V) ⊗ₜ[k] y,by simp⟩

/-- ALL linear-functional slices detect the full tensor inclusion image. -/
theorem mem_tensorImage_of_slices (V : Submodule k R) (z : R ⊗[k] R)
    (hz : ∀ φ : R →ₗ[k] k, slice φ z ∈ V) : z ∈ tensorImage V := by
  classical
  let b := Module.Free.chooseBasis k R
  let e := TensorProduct.equivFinsuppOfBasisRight (M := R) b
  have hcoeff (i) : e z i ∈ V := by
    have hc (w : R ⊗[k] R) : e w i = slice (b.coord i) w := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
      | tmul x y => simp [e,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    rw [hc]
    exact hz (b.coord i)
  have he : (e z).sum (fun i x => x ⊗ₜ[k] b i) = z :=
    (TensorProduct.equivFinsuppOfBasisRight_symm_apply b (e z)).symm.trans (e.symm_apply_apply z)
  rw [← he]
  exact (tensorImage V).sum_mem fun i _ => tmul_mem_tensorImage V (hcoeff i) (b i)

/-- Right-factor linear maps preserve the entire inclusion image. -/
theorem map_right_mem_tensorImage (V : Submodule k R) (f : R →ₗ[k] R)
    {z : R ⊗[k] R} (hz : z ∈ tensorImage V) :
    TensorProduct.map LinearMap.id f z ∈ tensorImage V := by
  obtain ⟨w,rfl⟩ := hz
  refine ⟨TensorProduct.map LinearMap.id f w,?_⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp

/-- Every slice of one tensor lies in a finite coefficient span. -/
theorem slice_finite_bound (z : R ⊗[k] R) :
    ∃ s : Finset R, ∀ φ : R →ₗ[k] k, slice φ z ∈ Submodule.span k (s : Set R) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun φ => by simp⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s∪t,fun φ => ?_⟩
    rw [map_add]
    exact (Submodule.span k (↑(s∪t) : Set R)).add_mem
      ((Submodule.span_mono (by intro x hx; exact Finset.mem_union_left t hx)) (hs φ))
      ((Submodule.span_mono (by intro x hx; exact Finset.mem_union_right s hx)) (ht φ))
  | tmul x y =>
    refine ⟨{x},fun φ => ?_⟩
    simpa only [slice_tmul,Finset.coe_singleton] using
      (Submodule.span k ({x} : Set R)).smul_mem (φ y) (Submodule.subset_span (Set.mem_singleton x))

variable (δ : R →ₗ[k] R ⊗[k] R) (S : Finset R)

/-- Finite span of all right slices of the generator comultiplications. -/
def carrier : Submodule k R :=
  Submodule.span k {x | ∃ r ∈ S, ∃ φ : R →ₗ[k] k, slice φ (δ r) = x}

theorem slice_mem_carrier (r : R) (hr : r ∈ S) (φ : R →ₗ[k] k) :
    slice φ (δ r) ∈ carrier δ S := Submodule.subset_span ⟨r,hr,φ,rfl⟩

theorem carrier_finite : Module.Finite k (carrier δ S) := by
  classical
  choose s hs using fun r => slice_finite_bound (δ r)
  let B := S.biUnion s
  have hle : carrier δ S ≤ Submodule.span k (B : Set R) := by
    apply Submodule.span_le.mpr
    rintro x ⟨r,hr,φ,rfl⟩
    apply Submodule.span_mono _ (hs r φ)
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨r,hr,hy⟩
  letI : Module.Finite k (Submodule.span k (B : Set R)) := Module.Finite.span_of_finite k B.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Counit recovers every generator inside the constructed finite carrier. -/
theorem generator_mem (ε : R →ₗ[k] k) (hε : ∀ r, slice ε (δ r) = r)
    (r : R) (hr : r ∈ S) : r ∈ carrier δ S := by
  rw [← hε r]
  exact slice_mem_carrier δ S r hr ε

/-- Slicing the last leg of the literal tensor associator retains ALL coefficients. -/
theorem slice_assoc (φ : R →ₗ[k] k) (x : R) (z : R ⊗[k] R) :
    slice φ ((TensorProduct.assoc k R R R).symm (x ⊗ₜ[k] z)) = x ⊗ₜ[k] slice φ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
  | tmul y z => simp only [TensorProduct.assoc_symm_tmul,slice_tmul,TensorProduct.tmul_smul]

/-- Full coassociativity makes each functional translate a genuine comodule operator. -/
theorem delta_slice
    (hδ : ∀ r, TensorProduct.map δ LinearMap.id (δ r) =
      (TensorProduct.assoc k R R R).symm (TensorProduct.map LinearMap.id δ (δ r)))
    (φ : R →ₗ[k] k) (r : R) :
    δ (slice φ (δ r)) = TensorProduct.map LinearMap.id ((slice φ).comp δ) (δ r) := by
  have hleft (z : R ⊗[k] R) :
      slice φ (TensorProduct.map δ LinearMap.id z) = δ (slice φ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  have hright (z : R ⊗[k] R) :
      slice φ ((TensorProduct.assoc k R R R).symm (TensorProduct.map LinearMap.id δ z)) =
        TensorProduct.map LinearMap.id ((slice φ).comp δ) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,slice_assoc,LinearMap.comp_apply]
  exact (hleft (δ r)).symm.trans ((congrArg (slice φ) (hδ r)).trans (hright (δ r)))

/-- The entire coaction of every constructed carrier vector has a true tensor preimage. -/
theorem carrier_stable
    (hδ : ∀ r, TensorProduct.map δ LinearMap.id (δ r) =
      (TensorProduct.assoc k R R R).symm (TensorProduct.map LinearMap.id δ (δ r)))
    {x : R} (hx : x ∈ carrier δ S) : δ x ∈ tensorImage (carrier δ S) := by
  refine Submodule.span_induction (p := fun x _ => δ x ∈ tensorImage (carrier δ S))
    (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun a x _ hx => ?_) hx
  · obtain ⟨r,hr,φ,rfl⟩ := hx
    rw [delta_slice δ hδ]
    apply map_right_mem_tensorImage
    exact mem_tensorImage_of_slices (carrier δ S) (δ r) (slice_mem_carrier δ S r hr)
  · simp
  · simpa only [map_add] using (tensorImage (carrier δ S)).add_mem hx hy
  · simpa only [map_smul] using (tensorImage (carrier δ S)).smul_mem a hx

/-- Literal inclusion of the full carrier tensor; injective by field flatness. -/
def tensorInclusion : carrier δ S ⊗[k] R →ₗ[k] R ⊗[k] R :=
  TensorProduct.map (carrier δ S).subtype LinearMap.id

theorem tensorInclusion_injective : Function.Injective (tensorInclusion δ S) :=
  Module.Flat.rTensor_preserves_injective_linearMap (carrier δ S).subtype
    (carrier δ S).injective_subtype

variable (hδ : ∀ r, TensorProduct.map δ LinearMap.id (δ r) =
  (TensorProduct.assoc k R R R).symm (TensorProduct.map LinearMap.id δ (δ r)))

/-- Whole comultiplication with its tensor-image codomain. -/
def rangeCoaction : carrier δ S →ₗ[k] LinearMap.range (tensorInclusion δ S) :=
  (δ.comp (carrier δ S).subtype).codRestrict _
    (fun x => carrier_stable δ S hδ x.property)

/-- Constructed finite coaction into the same coordinate tensor, not a certificate. -/
def coaction : carrier δ S →ₗ[k] carrier δ S ⊗[k] R :=
  (LinearEquiv.ofInjective (tensorInclusion δ S) (tensorInclusion_injective δ S)).symm.toLinearMap.comp
    (rangeCoaction δ S hδ)

/-- Every vector and all its comultiplication coefficients are retained. -/
theorem coaction_spec (x : carrier δ S) :
    tensorInclusion δ S (coaction δ S hδ x) = δ x.val :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (tensorInclusion δ S) (tensorInclusion_injective δ S)).apply_symm_apply
      (rangeCoaction δ S hδ x))

/-- Genuine counit equation of the restricted full coaction. -/
theorem coaction_counit (ε : R →ₗ[k] k) (hε : ∀ r, slice ε (δ r) = r)
    (x : carrier δ S) : slice ε (coaction δ S hδ x) = x := by
  apply (carrier δ S).injective_subtype
  change (slice ε (coaction δ S hδ x)).val = x.val
  have he (z : carrier δ S ⊗[k] R) :
      (slice ε z).val = slice ε (tensorInclusion δ S z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,Submodule.coe_add,ha,hb]
    | tmul a b => simp [tensorInclusion]
  rw [he,coaction_spec,hε]

/-- Entire coassociativity on the finite carrier and base ring. -/
theorem coaction_coassociativity (x : carrier δ S) :
    TensorProduct.map (coaction δ S hδ) LinearMap.id (coaction δ S hδ x) =
      (TensorProduct.assoc k (carrier δ S) R R).symm
        (TensorProduct.map LinearMap.id δ (coaction δ S hδ x)) := by
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (tensorInclusion δ S) (tensorInclusion_injective δ S)
  have hleft (z : carrier δ S ⊗[k] R) :
      TensorProduct.map (tensorInclusion δ S) LinearMap.id
        (TensorProduct.map (coaction δ S hδ) LinearMap.id z) =
      TensorProduct.map δ LinearMap.id (tensorInclusion δ S z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change tensorInclusion δ S (coaction δ S hδ a) ⊗ₜ[k] b = δ a.val ⊗ₜ[k] b
      rw [coaction_spec]
  have hright (z : carrier δ S ⊗[k] R) :
      TensorProduct.map (tensorInclusion δ S) LinearMap.id
        ((TensorProduct.assoc k (carrier δ S) R R).symm
          (TensorProduct.map LinearMap.id δ z)) =
      (TensorProduct.assoc k R R R).symm
        (TensorProduct.map LinearMap.id δ (tensorInclusion δ S z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change TensorProduct.map (tensorInclusion δ S) LinearMap.id
        ((TensorProduct.assoc k (carrier δ S) R R).symm (a ⊗ₜ[k] δ b)) =
        (TensorProduct.assoc k R R R).symm (a.val ⊗ₜ[k] δ b)
      generalize δ b = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [TensorProduct.tmul_add,map_add,hc,hd]
      | tmul c d => simp [tensorInclusion]
  change TensorProduct.map (tensorInclusion δ S) LinearMap.id
      (TensorProduct.map (coaction δ S hδ) LinearMap.id (coaction δ S hδ x)) =
    TensorProduct.map (tensorInclusion δ S) LinearMap.id
      ((TensorProduct.assoc k (carrier δ S) R R).symm
        (TensorProduct.map LinearMap.id δ (coaction δ S hδ x)))
  rw [hleft,hright,coaction_spec]
  exact hδ x.val
end LocalDensityMass.FiniteCoordinateSubcomodule
