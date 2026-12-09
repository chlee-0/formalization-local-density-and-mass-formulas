import LocalDensityMass.Foundations.Representations.RationalSubspaceRepresentation
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SchemeSubspaceCoefficients
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeChartRecovery
import LocalDensityMass.Foundations.HopfAlgebras.CocommutativeComoduleLine

/-! Whole forward/inverse coefficient equations for a finite list of
subspaces. The closed coefficient subscheme is constructed inside the
group. No flag variety or orbit-closedness certificate is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- An annihilator kills the entire scalar-extended subspace. -/
theorem slice_subspace_zero (W : Submodule k V) (φ : W.dualAnnihilator)
    (T : Type u) [CommRing T] [Algebra k T] (z : T ⊗[k] W) :
    slice φ.val (AlgebraTensorModule.lTensor T T W.subtype z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | tmul c w =>
    rw [AlgebraTensorModule.lTensor_tmul,slice_tmul]
    change φ.val w.val • c = 0
    rw [(Submodule.mem_dualAnnihilator φ.val).mp φ.property w.val w.property,zero_smul]

/-- Whole stability implies all forward AND inverse scalar equations. -/
theorem stable_scalar_annihilators (W : Submodule k V)
    (hW : CoactionInvariants.Stable (coaction G b r) W)
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) (d : Bool) (v : W) (φ : W.dualAnnihilator) :
    slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0 := by
  have h := subspaceOperators_intertwine G b r W hW T (directionPoint G p d) (1 ⊗ₜ[k] v)
  rw [AlgebraTensorModule.lTensor_tmul] at h
  change slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] W.subtype v)) = 0
  rw [← h]
  exact slice_subspace_zero W φ T _

/-- Annihilators detect a scalar multiple of a prescribed nonzero
line vector, over ANY commutative algebra, including nilpotents and zero. -/
theorem tensor_line_of_annihilators (v : V) (hv : v ≠ 0)
    (T : Type u) [CommRing T] [Algebra k T] (z : T ⊗[k] V)
    (hz : ∀ φ : (Submodule.span k {v}).dualAnnihilator, slice φ.val z = 0) :
    ∃ c : T, z = c ⊗ₜ[k] v := by
  obtain ⟨α,hα⟩ := Module.Projective.exists_dual_eq_one k hv
  refine ⟨slice α z,sub_eq_zero.mp (CocommutativeComodule.tensor_eq_zero _ ?_)⟩
  intro β
  let ψ : V →ₗ[k] k := β - (β v) • α
  have hψ : ψ ∈ (Submodule.span k {v}).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator ψ).mpr
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp only [ψ,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,hα,
      smul_eq_mul,mul_one,one_mul,sub_self,mul_zero]
  have he (w : T ⊗[k] V) : slice ψ w = slice β w - (β v) • slice α w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero,smul_zero,sub_self]
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]; abel
    | tmul c w =>
      simp only [slice_tmul,ψ,LinearMap.sub_apply,LinearMap.smul_apply,
        sub_smul,smul_smul,smul_eq_mul]
  have h := hz ⟨ψ,hψ⟩
  rw [he] at h
  rw [map_sub,slice_tmul]
  exact h

/-- Sum of all whole forward/inverse ideals for the given list. -/
def flagIdeal (s : List (Submodule k V)) : Ideal (coordinateRing G) :=
  ⨆ W ∈ s, subspaceIdeal G b r W

theorem subspaceIdeal_le_flagIdeal (s : List (Submodule k V))
    (W : Submodule k V) (hW : W ∈ s) :
    subspaceIdeal G b r W ≤ flagIdeal G b r s :=
  le_iSup_of_le W (le_iSup_of_le hW le_rfl)

/-- Killing the sum is exactly killing every member's entire coefficient ideal. -/
theorem flagIdeal_le_ker_iff (s : List (Submodule k V))
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    flagIdeal G b r s ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
    ∀ W ∈ s, ∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0 := by
  simp only [flagIdeal,iSup_le_iff,subspaceIdeal_le_ker_iff]

/-- The entire closed coefficient scheme, without reduction. -/
abbrev flagClosedObject (s : List (Submodule k V)) : Over (NaiveOrthogonal.Base (A := k)) :=
  affine (A := k) (coordinateRing G ⧸ flagIdeal G b r s)

def flagClosedInclusion (s : List (Submodule k V)) : flagClosedObject G b r s ⟶ G :=
  affineMap (Ideal.Quotient.mkₐ k (flagIdeal G b r s)) ≫ (ComponentAffine.globalIso G).inv

theorem flagClosedInclusion_closed (s : List (Submodule k V)) :
    IsClosedImmersion (flagClosedInclusion G b r s).left := by
  letI : IsClosedImmersion (affineMap (Ideal.Quotient.mkₐ k (flagIdeal G b r s))).left :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  letI : IsClosedImmersion (ComponentAffine.globalIso G).inv.left := by
    change IsClosedImmersion G.left.isoSpec.inv
    infer_instance
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Every scheme factors through this same closed scheme iff its global coordinate map kills the whole flag ideal. No affine test restriction. -/
theorem flagClosed_lift_iff (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃ q : X ⟶ flagClosedObject G b r s, q ≫ flagClosedInclusion G b r s = p) ↔
    flagIdeal G b r s ≤ RingHom.ker (NaiveOrthogonal.globalPullback p).toRingHom := by
  let I := flagIdeal G b r s
  let R := coordinateRing G
  let f := NaiveOrthogonal.globalPullback p
  let π := Ideal.Quotient.mkₐ k I
  constructor
  · rintro ⟨q,hq⟩
    let ψ := NaiveOrthogonal.affineOverHomEquiv (R ⧸ I) X q
    have hc : f = ψ.comp π := by
      change NaiveOrthogonal.globalPullback p = ψ.comp π
      rw [← RepresentationProjectiveCharts.globalIso_coordinates G p,← hq,
        flagClosedInclusion,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
        SmoothSchemeCenterFactorization.coordinates_postcompose]
    intro x hx
    change f x = 0
    rw [hc,AlgHom.comp_apply,show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro hf
    let ψ := Ideal.Quotient.liftₐ I f (fun x hx => hf hx)
    let q := (NaiveOrthogonal.affineOverHomEquiv (R ⧸ I) X).symm ψ
    refine ⟨q,?_⟩
    apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
    simp only [flagClosedInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
    rw [SmoothSchemeCenterFactorization.coordinates_postcompose,Equiv.apply_symm_apply]
    rw [RepresentationProjectiveCharts.globalIso_coordinates]
    change ψ.comp π = f
    ext x
    rfl

/-- The affine matrix equation is the same whole scheme equation,
using both directions of the existing Gamma(Spec T) equivalence. -/
theorem scheme_line_of_affine_line (v : V)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G)
    (c : T) (hc : (matrixPoints G b r T p).matrix.mulVec
      (PrimitiveLine.extend T (b.repr v)) = c • PrimitiveLine.extend T (b.repr v)) :
    ∃ a : NaiveOrthogonal.globalRing (affine (A := k) T),
      (RepresentationOrbit.arrays G b r (affine (A := k) T) p).matrix.mulVec
        (PrimitiveLine.extend _ (b.repr v)) = a • PrimitiveLine.extend _ (b.repr v) := by
  let e : NaiveOrthogonal.globalRing (affine (A := k) T) ≃ₐ[k] T :=
    NaiveOrthogonal.affineGlobalEquiv T
  refine ⟨e.symm c,?_⟩
  have he := PrimitiveLine.line_map (b.repr v) e.symm.toAlgHom _ c hc
  have hm : ((matrixPoints G b r T p).matrix.map e.symm.toAlgHom) =
      (RepresentationOrbit.arrays G b r (affine (A := k) T) p).matrix := by
    change (((RepresentationOrbit.arrays G b r (affine (A := k) T) p).matrix.map
      e.toAlgHom).map e.symm.toAlgHom) = _
    ext i j
    exact e.symm_apply_apply _
  rw [hm] at he
  exact he

/-- All annihilators detect the entire scalar-extended subspace,
by tensor right exactness, over every commutative algebra. -/
theorem tensor_subspace_iff_annihilators (W : Submodule k V)
    (T : Type u) [CommRing T] [Algebra k T] (z : T ⊗[k] V) :
    z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) ↔
      ∀ φ : W.dualAnnihilator, slice φ.val z = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ φ
    exact slice_subspace_zero W φ T w
  · intro hz
    have hzero : AlgebraTensorModule.lTensor T T W.mkQ z = 0 := by
      apply CocommutativeComodule.tensor_eq_zero
      intro ψ
      let φ : W.dualAnnihilator := ⟨ψ.comp W.mkQ,by
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro w hw
        simp only [LinearMap.comp_apply,show W.mkQ w = 0 from
          (Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]⟩
      have he (w : T ⊗[k] V) :
          slice ψ (AlgebraTensorModule.lTensor T T W.mkQ w) = slice φ.val w := by
        induction w using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add,hx,hy]
        | tmul c w =>
          simp only [AlgebraTensorModule.lTensor_tmul,slice_tmul]
          rfl
      rw [he]
      exact hz φ
    have hker : z ∈ LinearMap.ker (LinearMap.lTensor T W.mkQ) := hzero
    rw [_root_.lTensor_mkQ T W] at hker
    obtain ⟨w,hw⟩ := hker
    exact ⟨w,hw⟩

/-- Coefficients are precisely preservation of every vector in the whole
scalar subspace, in both directions. -/
theorem scalar_annihilators_iff_subspace_preserved (W : Submodule k V)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    (∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0) ↔
    ∀ (d : Bool) (z : T ⊗[k] V),
      z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
      operators G b r T (directionPoint G p d) z ∈
        LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) := by
  constructor
  · intro hp d z hz
    obtain ⟨w,rfl⟩ := hz
    induction w using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using
        (LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)).zero_mem
    | add x y hx hy =>
        simp only [map_add]
        exact (LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)).add_mem hx hy
    | tmul c v =>
        rw [AlgebraTensorModule.lTensor_tmul]
        have hfirst := (tensor_subspace_iff_annihilators W T
          (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val))).mpr (hp d v)
        have he : c ⊗ₜ[k] v.val = c • ((1 : T) ⊗ₜ[k] v.val) := by
          simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
        change operators G b r T (directionPoint G p d) (c ⊗ₜ[k] v.val) ∈
          LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)
        rw [he,map_smul]
        exact (LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)).smul_mem c hfirst
  · intro hp d v φ
    have hz : (1 : T) ⊗ₜ[k] v.val ∈
        LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) :=
      ⟨(1 : T) ⊗ₜ[k] v,rfl⟩
    exact (tensor_subspace_iff_annihilators W T _).mp (hp d _ hz) φ

/-- The flag ideal represents stabilization of all whole
scalar-extended subspaces in the given flag, including both inverse arrays. -/
theorem flagIdeal_le_ker_iff_subspaces (s : List (Submodule k V))
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    flagIdeal G b r s ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
    ∀ W ∈ s, ∀ (d : Bool) (z : T ⊗[k] V),
      z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
      operators G b r T (directionPoint G p d) z ∈
        LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) := by
  rw [flagIdeal_le_ker_iff]
  constructor
  · intro hp W hW
    exact (scalar_annihilators_iff_subspace_preserved G b r W T p).mp (hp W hW)
  · intro hp W hW
    exact (scalar_annihilators_iff_subspace_preserved G b r W T p).mpr (hp W hW)
end LocalDensityMass.SchemeLinear
