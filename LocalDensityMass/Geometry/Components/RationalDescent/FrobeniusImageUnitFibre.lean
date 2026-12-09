import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelResidueScalars
import LocalDensityMass.Foundations.LocalFields.MonogenicAugmentation
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageAlgebra

/-! The whole unit fibre of a Frobenius-power primitive image owns a
nilpotent augmentation. This does not assert that the image is reduced or that
an arbitrary finite additive image has nilpotent augmentation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.FrobeniusImageUnitFibre
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
  (B : Type u) [CommRing B] [Algebra k B] [GrpObj (affine (A := k) B)]
  (r : B) (hr : comultiplication (A := k) B r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)
  (n : ℕ)

include hr in
theorem power_primitive : comultiplication (A := k) B (r ^ (2 ^ n)) =
    1 ⊗ₜ[k] (r ^ (2 ^ n)) + (r ^ (2 ^ n)) ⊗ₜ[k] 1 := by
  letI := AffineHopf.hopf (k := k) B
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    have h := PrimitiveFrobeniusCoordinates.square_primitive k B (r ^ (2 ^ n))
      ((AffineHopf.primitive_iff B _).mpr ih)
    simpa only [pow_succ, pow_mul] using (AffineHopf.primitive_iff B _).mp h

abbrev image := PrimitiveImageAlgebra.algebra (k := k) B (r ^ (2 ^ n))
def imageGroup : GrpObj (affine (A := k) (image (k := k) B r n)) :=
  PrimitiveImageAlgebra.group (k := k) B (r ^ (2 ^ n)) (power_primitive B r hr n)
theorem imageProjection :
    letI := imageGroup B r hr n
    IsMonHom (AffineKernelPairTensor.projection (k := k) (image (k := k) B r n) B) :=
  PrimitiveImageAlgebra.projection_isMonHom (k := k) B _ (power_primitive B r hr n)

abbrev fibre :=
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  AffineKernelPairTensor.Kernel (k := k) (image (k := k) B r n) B
abbrev coordinate := NaiveOrthogonal.globalRing (fibre B r hr n)
def fibreGroup : GrpObj (fibre B r hr n) := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  exact GroupSchemeKernel.groupObject
    (AffineKernelPairTensor.projection (k := k) (image (k := k) B r n) B)
attribute [local instance] fibreGroup
local instance fibreAffine : IsAffine (fibre B r hr n).left := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI := GroupSchemeKernel.inclusion_closed
    (AffineKernelPairTensor.projection (k := k) (image (k := k) B r n) B)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion
    (AffineKernelPairTensor.projection (k := k) (image (k := k) B r n) B)).left
def fibreCoordinateGroup : GrpObj (affine (A := k) (coordinate B r hr n)) :=
  AffineFieldFlat.coordinateGroup (fibre B r hr n)
attribute [local instance] fibreCoordinateGroup

def restriction : B →ₐ[k] coordinate B r hr n := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  exact AffineKernelCoordinates.restriction (k := k) (image (k := k) B r n) B

/-- The unit fibre kills the power, with all nilpotents kept. -/
theorem restriction_power : restriction B r hr n (r ^ (2 ^ n)) = 0 := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  let s := PrimitiveImageAlgebra.generator (k := k) B (r ^ (2 ^ n))
  have h := AffineKernelCoordinates.restriction_scalar (k := k)
    (image (k := k) B r n) B s
  have he : counit (A := k) (image (k := k) B r n) s = 0 := by
    letI := AffineHopf.hopf (k := k) (image (k := k) B r n)
    exact AffineHopf.primitive_counit _ s ((AffineHopf.primitive_iff _ s).mpr
      (PrimitiveImageAlgebra.generator_comul (k := k) B _ (power_primitive B r hr n)))
  change restriction B r hr n (r ^ (2 ^ n)) =
    algebraMap k (coordinate B r hr n) (counit (A := k) (image (k := k) B r n) s) at h
  simpa only [he, map_zero] using h

theorem restriction_isMonHom : IsMonHom (affineMap (restriction B r hr n)) := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  letI : IsMonHom (ComponentAffine.globalIso (fibre B r hr n)).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso (fibre B r hr n)).inv := CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom (GroupSchemeKernel.inclusion
    (AffineKernelPairTensor.projection (k := k) (image (k := k) B r n) B)) :=
      GroupSchemeKernel.inclusion_isMonHom _
  change IsMonHom (affineMap (coordinates B _))
  rw [affineMap_coordinates]
  infer_instance

/-- The restriction counit is the counit, including its full scalar map. -/
theorem restriction_counit :
    (counit (A := k) (coordinate B r hr n)).comp (restriction B r hr n) = counit (A := k) B := by
  letI := restriction_isMonHom B r hr n
  apply (coordinatesEquiv B).symm.injective
  simp only [coordinatesEquiv, Equiv.coe_fn_symm_mk, affineMap_comp]
  simp only [counit, affineMap_coordinates]
  exact MonObj.one_comp _

/-- A monogenic source gives its whole fibre generator, not a residue basis certificate. -/
theorem generator_surjective
    (hs : Function.Surjective (Polynomial.aeval r : Polynomial k →ₐ[k] B)) :
    Function.Surjective (Polynomial.aeval (restriction B r hr n r) : Polynomial k →ₐ[k] coordinate B r hr n) := by
  letI := imageGroup B r hr n
  letI := imageProjection B r hr n
  have he : (restriction B r hr n).comp (Polynomial.aeval r) =
      Polynomial.aeval (restriction B r hr n r) := by
    apply Polynomial.algHom_ext
    simp
  intro z
  obtain ⟨b, hb⟩ := AffineKernelCoordinates.restriction_surjective (k := k) (image (k := k) B r n) B z
  obtain ⟨p, hp⟩ := hs b
  exact ⟨p, (AlgHom.congr_fun he p).symm.trans (congrArg (restriction B r hr n) hp |>.trans hb)⟩

/-- Nilpotent generator and exact augmentation ideal on the same whole fibre. -/
theorem augmentation_nilpotent
    (hs : Function.Surjective (Polynomial.aeval r : Polynomial k →ₐ[k] B)) :
    AffineKernelCoordinates.augmentation (k := k) (coordinate B r hr n) ^ (2 ^ n) = ⊥ := by
  have he : counit (A := k) (coordinate B r hr n) (restriction B r hr n r) = 0 := by
    rw [← AlgHom.comp_apply, restriction_counit]
    letI := AffineHopf.hopf (k := k) B
    exact AffineHopf.primitive_counit B r ((AffineHopf.primitive_iff B r).mpr hr)
  have hn : restriction B r hr n r ^ (2 ^ n) = 0 := by
    rw [← map_pow, restriction_power]
  exact MonogenicAugmentation.kernel_pow_eq_bot (counit (A := k) (coordinate B r hr n))
    (restriction B r hr n r) (generator_surjective B r hr n hs) he (2 ^ n) hn

end LocalDensityMass.FrobeniusImageUnitFibre

namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (r : R) (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

/-- Every primitive image supplies its monogenic presentation and
power-image unit fibre; augmentation nilpotence is a conclusion for every n. -/
theorem power_unit_fibre_nilpotent (n : ℕ) :
    let B := algebra (k := k) R r
    letI := group (k := k) R r hr
    let b := generator (k := k) R r
    let hb := generator_comul (k := k) R r hr
    letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B b hb n
    AffineKernelCoordinates.augmentation (k := k)
      (FrobeniusImageUnitFibre.coordinate B b hb n) ^ (2 ^ n) = ⊥ := by
  let B := algebra (k := k) R r
  letI := group (k := k) R r hr
  exact FrobeniusImageUnitFibre.augmentation_nilpotent B
    (generator (k := k) R r) (generator_comul (k := k) R r hr) n (polynomial_surjective (k := k) R r)

end LocalDensityMass.PrimitiveImageAlgebra
