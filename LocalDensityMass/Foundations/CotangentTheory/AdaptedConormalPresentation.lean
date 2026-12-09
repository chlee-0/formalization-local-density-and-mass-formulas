import LocalDensityMass.Foundations.CotangentTheory.AdaptedIdealGeneration

/-! The last center-valued-one shrinking retains the selected conormal
basis and its split independent differentials. No regular-sequence or divided
smoothness assertion is made. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.CenterOneConormalLocalization
open Algebra
universe u v w
variable {k : Type u} {T : Type v} [CommRing k] [CommRing T] [Algebra k T]
variable (P : Extension.{w} k T) (v : P.Ring) (hv : algebraMap P.Ring T v = 1)

/-- The further point retains the same center ring. -/
def point : Localization.Away v →ₐ[k] T :=
  AdaptedIdealGeneration.localizedPoint (IsScalarTower.toAlgHom k P.Ring T) v (hv.symm ▸ isUnit_one)

theorem point_apply (x : P.Ring) :
    point P v hv (algebraMap P.Ring (Localization.Away v) x) = algebraMap P.Ring T x :=
  AdaptedIdealGeneration.localizedPoint_apply _ _ _ _

theorem point_surjective : Function.Surjective (point P v hv) :=
  AdaptedIdealGeneration.localizedPoint_surjective _ _ _ P.algebraMap_surjective

/-- The extension is constructed from that surjection. -/
def extension : Extension k T := Extension.ofSurjective (point P v hv) (point_surjective P v hv)

theorem kernel : (extension P v hv).ker = P.ker.map (algebraMap P.Ring (Localization.Away v)) :=
  AdaptedIdealGeneration.localizedPoint_kernel _ _ _

def hom : P.Hom (extension P v hv) where
  toRingHom := algebraMap P.Ring (Localization.Away v)
  toRingHom_algebraMap x := (IsScalarTower.algebraMap_apply k P.Ring (Localization.Away v) x).symm
  algebraMap_toRingHom x := by
    change point P v hv (algebraMap P.Ring (Localization.Away v) x) = algebraMap P.Ring T x
    exact point_apply P v hv x

def conormalMap : P.Cotangent →ₗ[T] (extension P v hv).Cotangent :=
  Extension.Cotangent.map (hom P v hv)

theorem conormalMap_mk (x : P.ker) :
    conormalMap P v hv (Extension.Cotangent.mk x) = Extension.Cotangent.mk
      ⟨algebraMap P.Ring (Localization.Away v) x, by
        change point P v hv (algebraMap P.Ring (Localization.Away v) x) = 0
        rw [point_apply, x.property]⟩ := rfl

/-- Clearing denominators in the kernel and its square proves bijectivity;
the denominator is exactly one in the center. -/
theorem conormalMap_bijective : Function.Bijective (conormalMap P v hv) := by
  let Q := extension P v hv
  letI : Algebra (Localization.Away v) T := Q.algebra₂
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective x
    obtain ⟨y, rfl⟩ := Extension.Cotangent.mk_surjective y
    rw [conormalMap_mk, conormalMap_mk, Extension.Cotangent.mk_eq_mk_iff_sub_mem] at h
    change algebraMap P.Ring (Localization.Away v) x.val -
      algebraMap P.Ring (Localization.Away v) y.val ∈ Q.ker ^ 2 at h
    have hpower : Q.ker ^ 2 = (P.ker ^ 2).map (algebraMap P.Ring (Localization.Away v)) :=
      (congrArg (fun I : Ideal (Localization.Away v) => I ^ 2) (kernel P v hv)).trans
        (Ideal.map_pow (algebraMap P.Ring (Localization.Away v)) P.ker 2).symm
    have hmem : algebraMap P.Ring (Localization.Away v) (x.val - y.val) ∈
        (P.ker ^ 2).map (algebraMap P.Ring (Localization.Away v)) := by
      have h' := (congrArg (fun I : Ideal (Localization.Away v) =>
        algebraMap P.Ring (Localization.Away v) x.val -
          algebraMap P.Ring (Localization.Away v) y.val ∈ I) hpower).mp h
      simpa only [map_sub] using h'
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers v)] at hmem
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmem
    have he : (algebraMap P.Ring T v) ^ j • Extension.Cotangent.mk x =
        (algebraMap P.Ring T v) ^ j • Extension.Cotangent.mk y := by
      rw [← map_pow, algebraMap_smul, algebraMap_smul,
        ← (Extension.Cotangent.mk (P := P)).map_smul,
        ← (Extension.Cotangent.mk (P := P)).map_smul,
        Extension.Cotangent.mk_eq_mk_iff_sub_mem]
      simpa only [SetLike.val_smul, smul_eq_mul, ← mul_sub] using hj
    simpa only [hv, one_pow, one_smul] using he
  · intro y
    obtain ⟨z, rfl⟩ := Extension.Cotangent.mk_surjective y
    have hz : z.val ∈ P.ker.map (algebraMap P.Ring (Localization.Away v)) := (kernel P v hv) ▸ z.property
    obtain ⟨⟨b, s⟩, hb⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers v) (Localization.Away v)).mp hz
    obtain ⟨j, hj⟩ := s.property
    refine ⟨Extension.Cotangent.mk b, ?_⟩
    have he : (algebraMap P.Ring T v) ^ j • Extension.Cotangent.mk z =
        conormalMap P v hv (Extension.Cotangent.mk b) := by
      rw [← map_pow]
      rw [← point_apply P v hv (v ^ j)]
      change algebraMap (Localization.Away v) T (algebraMap P.Ring (Localization.Away v) (v ^ j)) • Extension.Cotangent.mk z = _
      rw [algebraMap_smul]
      let r : Q.Ring := algebraMap P.Ring (Localization.Away v) (v ^ j)
      have hsm : r • Extension.Cotangent.mk z =
          Extension.Cotangent.mk (r • z : Q.ker) :=
        ((Extension.Cotangent.mk (P := Q)).map_smul r z).symm
      refine hsm.trans ?_
      rw [conormalMap_mk]
      congr 1
      apply Subtype.ext
      have hval : ((r • z : Q.ker) : Q.Ring) = r * (z : Q.Ring) := rfl
      let denominator : Q.Ring := algebraMap P.Ring (Localization.Away v) (s : P.Ring)
      let coefficient : Q.Ring := algebraMap P.Ring (Localization.Away v) (b : P.Ring)
      have hs : r = denominator := congrArg (algebraMap P.Ring (Localization.Away v)) hj
      have hb' : (z : Q.Ring) * denominator = coefficient := hb
      exact hval.trans (((mul_comm r (z : Q.Ring)).trans
        (congrArg (fun a : Q.Ring => (z : Q.Ring) * a) hs)).trans hb')
    simpa only [hv, one_pow, one_smul] using he.symm

/-- This is the coefficient map, made into an equivalence. -/
def conormalEquiv : P.Cotangent ≃ₗ[T] (extension P v hv).Cotangent :=
  LinearEquiv.ofBijective (conormalMap P v hv) (conormalMap_bijective P v hv)

theorem conormalEquiv_mk (x : P.ker) :
    conormalEquiv P v hv (Extension.Cotangent.mk x) = conormalMap P v hv (Extension.Cotangent.mk x) := rfl

/-- Surjective scalar reduction discards a scalar generator that reduces to
zero, and retains every selected equation in the full residue kernel. -/
theorem kernel_eq_span_of_reduction {E : Type*} [CommRing E]
    (q : E →+* P.Ring) (hq : Function.Surjective q) (π : E)
    {ι : Type*} (g : ι → E) (hπ : q π = 0)
    (hgen : P.ker.comap q = Ideal.span {π} ⊔ Ideal.span (Set.range g)) :
    P.ker = Ideal.span (Set.range (fun i => q (g i))) := by
  rw [← Ideal.map_comap_of_surjective q hq P.ker, hgen, Ideal.map_sup,
    Ideal.map_span, Ideal.map_span]
  simp only [Set.image_singleton, hπ, Ideal.span_singleton_zero, bot_sup_eq,
    ← Set.range_comp]
  rfl

end LocalDensityMass.CenterOneConormalLocalization

namespace LocalDensityMass.FinalTensorConormal
open Algebra
universe u v w z
variable {A : Type u} {k : Type v} {E : Type w} {T : Type z}
  [CommRing A] [CommRing k] [CommRing E] [CommRing T]
  [Algebra A k] [Algebra A E] [Algebra k T] [Algebra A T] [IsScalarTower A k T]
variable (f : E →ₐ[A] T)
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The canonical residue point on the entire integral chart. -/
def residuePoint : k ⊗[A] E →ₐ[k] T :=
  Algebra.TensorProduct.lift (Algebra.ofId k T) f (fun _ _ => Commute.all _ _)

theorem residuePoint_tmul (t : k) (x : E) :
    residuePoint (k := k) f (t ⊗ₜ[A] x) = algebraMap k T t * f x :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem residuePoint_includeRight (x : E) : residuePoint (k := k) f (1 ⊗ₜ[A] x) = f x := by
  rw [residuePoint_tmul, map_one, one_mul]

theorem residuePoint_surjective (hf : Function.Surjective f) : Function.Surjective (residuePoint (k := k) f) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨1 ⊗ₜ[A] x, residuePoint_includeRight (k := k) f x⟩

def extension (hf : Function.Surjective f) : Extension k T :=
  Extension.ofSurjective (residuePoint (k := k) f) (residuePoint_surjective f hf)

variable (hf : Function.Surjective f) (v : E) (hv : f v = 1)

def integralPoint : Localization.Away v →ₐ[A] T :=
  AdaptedIdealGeneration.localizedPoint f v (hv.symm ▸ isUnit_one)

include hf in
theorem integralPoint_surjective : Function.Surjective (integralPoint f v hv) :=
  AdaptedIdealGeneration.localizedPoint_surjective _ _ _ hf

def finalExtension : Extension k T :=
  extension (k := k) (integralPoint f v hv) (integralPoint_surjective f hf v hv)

include hv in
theorem reduced_value : algebraMap (extension (k := k) f hf).Ring T
    (algebraMap E (k ⊗[A] E) v) = 1 := by
  change residuePoint (k := k) f (1 ⊗ₜ[A] v) = 1
  rw [residuePoint_includeRight, hv]

/-- The two residue points commute with the scalar-localization comparison. -/
theorem point_commutes :
    (residuePoint (k := k) (integralPoint f v hv)).comp (ResidueChartLocalization.equiv A k E v).toAlgHom =
    CenterOneConormalLocalization.point (extension (k := k) f hf) (algebraMap E (k ⊗[A] E) v)
      (reduced_value (k := k) f hf v hv) := by
  apply IsLocalization.algHom_ext (R := k) (A := k ⊗[A] E)
    (L := Localization.Away (algebraMap E (k ⊗[A] E) v))
    (Submonoid.powers (algebraMap E (k ⊗[A] E) v))
  apply Algebra.TensorProduct.ext'
  intro t x
  change residuePoint (k := k) (integralPoint f v hv)
    (ResidueChartLocalization.equiv A k E v
      (algebraMap (k ⊗[A] E) (Localization.Away (algebraMap E (k ⊗[A] E) v)) (t ⊗ₜ[A] x))) =
    CenterOneConormalLocalization.point (extension (k := k) f hf) (algebraMap E (k ⊗[A] E) v)
      (reduced_value (k := k) f hf v hv)
      (algebraMap (k ⊗[A] E) (Localization.Away (algebraMap E (k ⊗[A] E) v)) (t ⊗ₜ[A] x))
  rw [ResidueChartLocalization.equiv_apply, residuePoint_tmul]
  have hc := CenterOneConormalLocalization.point_apply (extension (k := k) f hf)
    (algebraMap E (k ⊗[A] E) v) (reduced_value (k := k) f hf v hv) (t ⊗ₜ[A] x)
  change CenterOneConormalLocalization.point (extension (k := k) f hf)
    (algebraMap E (k ⊗[A] E) v) (reduced_value (k := k) f hf v hv)
    (algebraMap (k ⊗[A] E) (Localization.Away (algebraMap E (k ⊗[A] E) v)) (t ⊗ₜ[A] x)) =
    residuePoint (k := k) f (t ⊗ₜ[A] x) at hc
  rw [hc]
  change algebraMap k T t * AdaptedIdealGeneration.localizedPoint f v _
    (algebraMap E (Localization.Away v) x) = residuePoint (k := k) f (t ⊗ₜ[A] x)
  rw [AdaptedIdealGeneration.localizedPoint_apply, residuePoint_tmul]

/-- Coefficient maps identify the old conormal with the canonical
residue extension of the FINAL integral open. -/
def conormalEquiv : (extension (k := k) f hf).Cotangent ≃ₗ[T] (finalExtension (k := k) f hf v hv).Cotangent :=
  (CenterOneConormalLocalization.conormalEquiv (extension (k := k) f hf)
    (algebraMap E (k ⊗[A] E) v) (reduced_value (k := k) f hf v hv)).trans
    (ConormalEquivalence.equiv
      (CenterOneConormalLocalization.extension (extension (k := k) f hf)
        (algebraMap E (k ⊗[A] E) v) (reduced_value (k := k) f hf v hv))
      (finalExtension (k := k) f hf v hv) (ResidueChartLocalization.equiv A k E v)
      (AlgEquiv.refl : T ≃ₐ[k] T) (fun x => AlgHom.congr_fun (point_commutes (k := k) f hf v hv) x) rfl rfl)

theorem conormalEquiv_mk (x : (extension (k := k) f hf).ker) :
    conormalEquiv (k := k) f hf v hv (Extension.Cotangent.mk x) = Extension.Cotangent.mk
      ⟨ResidueChartLocalization.coefficientMap A k E v x.val, by
        change residuePoint (k := k) (integralPoint f v hv) (ResidueChartLocalization.coefficientMap A k E v x.val) = 0
        have hforward := ResidueChartLocalization.forward_apply A k E v x.val
        have hc := AlgHom.congr_fun (point_commutes (k := k) f hf v hv)
          (algebraMap (k ⊗[A] E) (Localization.Away (algebraMap E (k ⊗[A] E) v)) x.val)
        have hp := CenterOneConormalLocalization.point_apply (extension (k := k) f hf)
          (algebraMap E (k ⊗[A] E) v) (reduced_value (k := k) f hf v hv) x.val
        exact (congrArg (residuePoint (k := k) (integralPoint f v hv)) hforward).symm.trans
          (hc.trans (hp.trans x.property))⟩ := by
  change Extension.Cotangent.mk (P := finalExtension (k := k) f hf v hv)
    ⟨ResidueChartLocalization.equiv A k E v
      (algebraMap (k ⊗[A] E) (Localization.Away (algebraMap E (k ⊗[A] E) v)) x.val), _⟩ = _
  congr 1
  apply Subtype.ext
  exact ResidueChartLocalization.forward_apply A k E v x.val

/-- The selected integral classes survive in the literal final tensor model. -/
def basis {ι : Type*} (b : Module.Basis ι T (extension (k := k) f hf).Cotangent) :
    Module.Basis ι T (finalExtension (k := k) f hf v hv).Cotangent := b.map (conormalEquiv (k := k) f hf v hv)

theorem basis_apply {ι : Type*} (b : Module.Basis ι T (extension (k := k) f hf).Cotangent)
    (g : ι → E) (hg : ∀ i, f (g i) = 0)
    (hb : ∀ i, b i = Extension.Cotangent.mk
      ⟨1 ⊗ₜ[A] g i, by change residuePoint (k := k) f _ = 0; rw [residuePoint_includeRight, hg]⟩) (i : ι) :
    basis (k := k) f hf v hv b i = Extension.Cotangent.mk
      ⟨1 ⊗ₜ[A] algebraMap E (Localization.Away v) (g i), by
        change residuePoint (k := k) (integralPoint f v hv) _ = 0
        rw [residuePoint_includeRight]
        exact (AdaptedIdealGeneration.localizedPoint_apply f v _ (g i)).trans (hg i)⟩ := by
  rw [basis, Module.Basis.map_apply, hb, conormalEquiv_mk]
  rfl

/-- Full integral ideal generation pulls forward to the entire canonical
final residue kernel; pi disappears under the same scalar reduction. -/
theorem finalKernel_generated (π : A) (hk : Function.Surjective (algebraMap A k))
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    {ι : Type*} (g : ι → E)
    (heq : RingHom.ker (integralPoint f v hv).toRingHom =
      (Ideal.span {algebraMap A E π} ⊔ Ideal.span (Set.range g)).map
        (algebraMap E (Localization.Away v))) :
    (finalExtension (k := k) f hf v hv).ker =
      Ideal.span (Set.range (fun i => (1 ⊗ₜ[A] algebraMap E (Localization.Away v) (g i) :
        (finalExtension (k := k) f hf v hv).Ring))) := by
  let Q := finalExtension (k := k) f hf v hv
  let R := Localization.Away v
  let q : R →+* (k ⊗[A] R) := (Algebra.TensorProduct.includeRight : R →ₐ[A] k ⊗[A] R).toRingHom
  have hcomap : Q.ker.comap q = RingHom.ker (integralPoint f v hv).toRingHom := by
    ext x
    change residuePoint (k := k) (integralPoint f v hv) (1 ⊗ₜ[A] x) = 0 ↔ _
    rw [residuePoint_includeRight]
    rfl
  have hπk : algebraMap A k π = 0 := by
    change π ∈ RingHom.ker (algebraMap A k)
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hπ : q (algebraMap A R π) = 0 := by
    have hc := (Algebra.TensorProduct.includeRight : R →ₐ[A] k ⊗[A] R).commutes π
    rw [IsScalarTower.algebraMap_apply A k (k ⊗[A] R), hπk, map_zero] at hc
    exact hc
  have hgen : Q.ker.comap q = Ideal.span {algebraMap A R π} ⊔
      Ideal.span (Set.range (fun i => algebraMap E R (g i))) := by
    rw [hcomap]
    change RingHom.ker (integralPoint f v hv).toRingHom =
      (Ideal.span {algebraMap A E π} ⊔ Ideal.span (Set.range g)).map
        (algebraMap E R) at heq
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, ← Set.range_comp] at heq
    have hscalar : algebraMap E R (algebraMap A E π) = algebraMap A R π :=
      (IsScalarTower.algebraMap_apply A E R π).symm
    exact heq.trans (congrArg₂ (fun I J : Ideal R => I ⊔ J)
      (congrArg (fun x : R => Ideal.span {x}) hscalar) rfl)
  exact CenterOneConormalLocalization.kernel_eq_span_of_reduction Q q
    (Algebra.TensorProduct.includeRight_surjective R hk) (algebraMap A R π)
    (fun i => algebraMap E R (g i)) hπ hgen

variable [Algebra.Smooth A E] [Algebra.Smooth k T]

omit [Algebra.Smooth k T] in
/-- Old ambient smoothness and scalar change derive smoothness of the FINAL residue ambient. This is not divided ambient smoothness. -/
theorem finalAmbient_smooth : Algebra.Smooth k (finalExtension (k := k) f hf v hv).Ring := by
  letI : Algebra.Smooth E (Localization.Away v) := Algebra.Smooth.of_isLocalization_Away v
  letI : Algebra.Smooth A (Localization.Away v) := Algebra.Smooth.comp A E (Localization.Away v)
  change Algebra.Smooth k (k ⊗[A] Localization.Away v)
  infer_instance

/-- Smoothness of the residue ambient and center derives a splitting
of the same final conormal differential. -/
def differentialCoordinates {ι : Type*} (b : Module.Basis ι T (extension (k := k) f hf).Cotangent) :
    (finalExtension (k := k) f hf v hv).CotangentSpace →ₗ[T] (ι →₀ T) := by
  let Q := finalExtension (k := k) f hf v hv
  letI : Algebra.Smooth k Q.Ring := finalAmbient_smooth f hf v hv
  exact (basis (k := k) f hf v hv b).repr.toLinearMap.comp (SmoothCenterPresentation.conormalRetraction Q)

theorem differentialCoordinates_apply {ι : Type*}
    (b : Module.Basis ι T (extension (k := k) f hf).Cotangent) (i : ι) :
    differentialCoordinates (k := k) f hf v hv b
      ((finalExtension (k := k) f hf v hv).cotangentComplex (basis (k := k) f hf v hv b i)) =
      Finsupp.single i 1 := by
  classical
  let Q := finalExtension (k := k) f hf v hv
  letI : Algebra.Smooth k Q.Ring := finalAmbient_smooth f hf v hv
  change (basis (k := k) f hf v hv b).repr
    (SmoothCenterPresentation.conormalRetraction Q (Q.cotangentComplex _)) = _
  have he := LinearMap.congr_fun (SmoothCenterPresentation.conormalRetraction_comp Q)
    (basis (k := k) f hf v hv b i)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at he
  rw [he, Module.Basis.repr_self]

/-- The selected final differentials are independent over the center,
with no cancellation in the Kahler differential module. -/
theorem selectedDifferentials_linearIndependent {ι : Type*}
    (b : Module.Basis ι T (extension (k := k) f hf).Cotangent) :
    LinearIndependent T (fun i => (finalExtension (k := k) f hf v hv).cotangentComplex
      (basis (k := k) f hf v hv b i)) := by
  let Q := finalExtension (k := k) f hf v hv
  letI : Algebra.Smooth k Q.Ring := finalAmbient_smooth f hf v hv
  exact (basis (k := k) f hf v hv b).linearIndependent.map' Q.cotangentComplex
    (LinearMap.ker_eq_bot.mpr (SmoothCenterPresentation.conormal_injective Q))

end LocalDensityMass.FinalTensorConormal

namespace LocalDensityMass.AdaptedConormalPresentation
universe u v w
variable {k : Type u} {T : Type v} [CommRing k] [CommRing T] [Algebra k T]
variable (P : Algebra.Extension.{w} k T)
  [Algebra.FormallySmooth k P.Ring] [Algebra.FormallySmooth k T]

/-- A basis of the real conormal gives split independent differentials
when the ambient and target are formally smooth. -/
theorem basis_differentials_split {ι : Type*} (b : Module.Basis ι T P.Cotangent) :
    LinearIndependent T (fun i => P.cotangentComplex (b i)) ∧
      ∃ l : P.CotangentSpace →ₗ[T] (ι →₀ T),
        ∀ i, l (P.cotangentComplex (b i)) = Finsupp.single i 1 := by
  classical
  refine ⟨b.linearIndependent.map' P.cotangentComplex
    (LinearMap.ker_eq_bot.mpr (SmoothCenterPresentation.conormal_injective P)),
    b.repr.toLinearMap.comp (SmoothCenterPresentation.conormalRetraction P), ?_⟩
  intro i
  change b.repr (SmoothCenterPresentation.conormalRetraction P (P.cotangentComplex (b i))) = _
  have he := LinearMap.congr_fun (SmoothCenterPresentation.conormalRetraction_comp P) (b i)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at he
  rw [he, Module.Basis.repr_self]

end LocalDensityMass.AdaptedConormalPresentation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def adaptedPresentationClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def adaptedPresentationClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def adaptedPresentationClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def adaptedPresentationClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance adaptedPresentationClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def adaptedPresentationQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def adaptedPresentationAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def adaptedPresentationCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def adaptedPresentationCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def adaptedPresentationCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def adaptedPresentationCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def adaptedPresentationCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def adaptedPresentationCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def adaptedPresentationCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance adaptedPresentationCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance adaptedPresentationResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))

variable [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Canonical tensor residue extension of the FINAL integral open. -/
def adaptedResidueExtension (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) :
    Algebra.Extension k (CoordinateCenter G a c k u) :=
  FinalTensorConormal.finalExtension (k := k) (localCoordinates G a c k u)
    (localCoordinates_surjective G a c k hk u) v hv

local instance adaptedPresentationFinalRing (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    CommRing (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (CommRing (k ⊗[A] Localization.Away v))
local instance adaptedPresentationFinalAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    Algebra k (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (Algebra k (k ⊗[A] Localization.Away v))

omit [Fintype k] in
/-- The previous transported point equals the literal canonical tensor point. -/
theorem tensorExtension_eq_canonical (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    tensorCenterExtension G a c k hk u = FinalTensorConormal.extension (k := k)
      (localCoordinates G a c k u) (localCoordinates_surjective G a c k hk u) := by
  unfold tensorCenterExtension FinalTensorConormal.extension FinalTensorConormal.residuePoint
  simp only [changedResiduePoint_eq]

/-- The old point equality induces its conormal map. -/
def canonicalConormalEquiv (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    (tensorCenterExtension G a c k hk u).Cotangent ≃ₗ[CoordinateCenter G a c k u]
      (FinalTensorConormal.extension (k := k) (localCoordinates G a c k u)
        (localCoordinates_surjective G a c k hk u)).Cotangent :=
  ConormalEquivalence.equiv (tensorCenterExtension G a c k hk u)
    (FinalTensorConormal.extension (k := k) (localCoordinates G a c k u)
      (localCoordinates_surjective G a c k hk u)) AlgEquiv.refl AlgEquiv.refl
    (fun x => (AlgHom.congr_fun (changedResiduePoint_eq G a c k hk u) x).symm) rfl rfl

/-- The real conormal coefficient equivalence retains the selected equations. -/
def adaptedConormalEquiv (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) :
    (tensorCenterExtension G a c k hk u).Cotangent ≃ₗ[CoordinateCenter G a c k u]
      (adaptedResidueExtension G a c k hk u v hv).Cotangent :=
  (canonicalConormalEquiv G a c k hk u).trans
    (FinalTensorConormal.conormalEquiv (k := k) (localCoordinates G a c k u)
      (localCoordinates_surjective G a c k hk u) v hv)

omit [Fintype k] in
/-- Every selected integral generator vanishes at the open-center point. -/
theorem selectedGenerator_zero (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (i : Fin (centerGeneratorCount G a c k)) :
    localCoordinates G a c k u
      (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) = 0 := by
  have h := tensorCenterGenerator_mem G a c k hk u i
  change changedResiduePoint G a c k hk u _ = 0 at h
  exact (AlgHom.congr_fun (changedResiduePoint_includeRight G a c k hk u) _).symm.trans h

/-- Final reduced integral equation in the residue kernel. -/
def adaptedEquations (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) (i : Fin (centerGeneratorCount G a c k)) :
    (adaptedResidueExtension G a c k hk u v hv).ker :=
  ⟨1 ⊗ₜ[A]
    algebraMap (CoordinateAmbient G a c u) (Localization.Away v)
      (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)), by
    change FinalTensorConormal.residuePoint (k := k)
      (FinalTensorConormal.integralPoint (localCoordinates G a c k u) v hv) _ = 0
    rw [FinalTensorConormal.residuePoint_includeRight]
    exact (AdaptedIdealGeneration.localizedPoint_apply _ v _ _).trans
      (selectedGenerator_zero G a c k hk u i)⟩

/-- Its literal conormal class. -/
def adaptedConormalGenerators (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) (i : Fin (centerGeneratorCount G a c k)) :
    (adaptedResidueExtension G a c k hk u v hv).Cotangent :=
  Algebra.Extension.Cotangent.mk (adaptedEquations G a c k hk u v hv i)

omit [Fintype k] in
theorem adaptedConormalEquiv_generator (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) (i : Fin (centerGeneratorCount G a c k)) :
    adaptedConormalEquiv G a c k hk u v hv (tensorConormalGenerators G a c k hk u i) =
      adaptedConormalGenerators G a c k hk u v hv i := by
  change FinalTensorConormal.conormalEquiv (k := k) (localCoordinates G a c k u)
    (localCoordinates_surjective G a c k hk u) v hv (Algebra.Extension.Cotangent.mk _) = _
  exact FinalTensorConormal.conormalEquiv_mk (k := k) (localCoordinates G a c k u)
    (localCoordinates_surjective G a c k hk u) v hv _

omit [Fintype k] in
/-- This differential is of the same selected integral equation on the final open. -/
theorem adaptedConormalGenerators_d (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) (i : Fin (centerGeneratorCount G a c k)) :
    let Q := adaptedResidueExtension G a c k hk u v hv
    letI : Algebra Q.Ring (CoordinateCenter G a c k u) := Q.algebra₂
    letI : Module Q.Ring (CoordinateCenter G a c k u) := Algebra.toModule
    Q.cotangentComplex (adaptedConormalGenerators G a c k hk u v hv i) =
      1 ⊗ₜ[Q.Ring] KaehlerDifferential.D k Q.Ring
        (1 ⊗ₜ[A] algebraMap (CoordinateAmbient G a c u) (Localization.Away v)
          (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i))) :=
  Algebra.Extension.cotangentComplex_mk _ _

omit [Fintype k] in
/-- Smoothness of the final residue ambient is derived from the old chart. -/
theorem adaptedResidueAmbient_smooth (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1) :
    Algebra.Smooth k (adaptedResidueExtension G a c k hk u v hv).Ring := by
  letI := coordinateAmbient_smooth G a c u
  exact FinalTensorConormal.finalAmbient_smooth (k := k) (localCoordinates G a c k u)
    (localCoordinates_surjective G a c k hk u) v hv

omit [Fintype k] in
/-- Integral ideal generation and the reduction kernel remove pi
and give the entire final residue kernel generated by the selected equations. -/
theorem adaptedResidueKernel_generated
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : localCoordinates G a c k u v = 1)
    (d : ℕ) (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (heq : RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v
        (hv.symm ▸ isUnit_one)).toRingHom =
      (Ideal.span {algebraMap A (CoordinateAmbient G a c u) π} ⊔
        Ideal.span (Set.range (fun i : Fin d =>
          algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))).map
        (algebraMap (CoordinateAmbient G a c u) (Localization.Away v))) :
    (adaptedResidueExtension G a c k hk u v hv).ker =
      Ideal.span (Set.range (fun i : Fin d => (adaptedEquations G a c k hk u v hv (j i)).val)) := by
  exact FinalTensorConormal.finalKernel_generated (k := k) (localCoordinates G a c k u)
    (localCoordinates_surjective G a c k hk u) v hv π hk hker
    (fun i : Fin d => algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
      (centerGenerators G a c k (j i))) heq

variable [Algebra.FiniteType A B]

/-- One identity-compatible final open retains full integral ideal
generation, a selected conormal basis, and split independent differentials. -/
def AdaptedDifferentialNeighborhood (hk : Function.Surjective (algebraMap A k)) (π : A) : Prop :=
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ hv : localCoordinates G a c k u v = 1,
      IsUnit (neighborhoodCounit G a c hε u hu v) ∧
      RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v
        (hv.symm ▸ isUnit_one)).toRingHom =
      (Ideal.span {algebraMap A (CoordinateAmbient G a c u) π} ⊔
        Ideal.span (Set.range (fun i : Fin d =>
          algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))).map
        (algebraMap (CoordinateAmbient G a c u) (Localization.Away v)) ∧
      (adaptedResidueExtension G a c k hk u v hv).ker =
        Ideal.span (Set.range (fun i : Fin d => (adaptedEquations G a c k hk u v hv (j i)).val)) ∧
      ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
        (adaptedResidueExtension G a c k hk u v hv).Cotangent,
        (∀ i, b i = adaptedConormalGenerators G a c k hk u v hv (j i)) ∧
        LinearIndependent (CoordinateCenter G a c k u) (fun i =>
          (adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) ∧
        ∃ l : (adaptedResidueExtension G a c k hk u v hv).CotangentSpace →ₗ[CoordinateCenter G a c k u]
          (Fin d →₀ CoordinateCenter G a c k u),
          ∀ i, l ((adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) = Finsupp.single i 1

theorem adaptedDifferentialNeighborhood_exists
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    AdaptedDifferentialNeighborhood G a c k hε hk π := by
  obtain ⟨u, hu, d, j, b, hb, v, hvunit, hv, hunit, _, heq⟩ :=
    integralAdaptedNeighborhood_exists G a c k hε hk π hker hreflect
  let Q := adaptedResidueExtension G a c k hk u v hv
  let b' : Module.Basis (Fin d) (CoordinateCenter G a c k u) Q.Cotangent :=
    b.map (adaptedConormalEquiv G a c k hk u v hv)
  letI : Algebra.Smooth k Q.Ring := adaptedResidueAmbient_smooth G a c k hk u v hv
  letI : Algebra.Smooth k (k ⊗[A] Localization.Away v) :=
    adaptedResidueAmbient_smooth G a c k hk u v hv
  have hformal : Algebra.FormallySmooth k Q.Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (k ⊗[A] Localization.Away v))
  letI : Algebra.Smooth k (CoordinateCenter G a c k u) := coordinateCenter_smooth G a c k u
  have htformal : Algebra.FormallySmooth k (CoordinateCenter G a c k u) := inferInstance
  have hs := @AdaptedConormalPresentation.basis_differentials_split
    k (CoordinateCenter G a c k u) _ _ _ Q hformal htformal (Fin d) b'
  refine ⟨u, hu, d, j, v, hv, hunit, heq,
    adaptedResidueKernel_generated G a c k hk π hker u v hv d j heq, b', ?_, hs.1, hs.2⟩
  intro i
  rw [Module.Basis.map_apply, hb, adaptedConormalEquiv_generator]

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the selected conormal basis and split independent
differentials on the same final identity-compatible integral adapted open. -/
theorem geometricDilatationStage_adaptedDifferentials
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.AdaptedDifferentialNeighborhood G a c κ hε D.reduction_surjective D.uniformizer := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hε, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.adaptedDifferentialNeighborhood_exists G a c κ hε
    D.reduction_surjective D.uniformizer D.reduction_kernel hreflect⟩

end LocalDensityMass.BasedLattice
