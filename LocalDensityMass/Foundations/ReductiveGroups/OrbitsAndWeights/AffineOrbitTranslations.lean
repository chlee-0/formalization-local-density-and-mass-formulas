import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitMap
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Rational translations preserve the full affine orbit image

Inverse rational right translation defines a left action on all prime ideals,
not just on rational or closed points. Its translations are continuous and
preserve the full image of the orbit morphism and its closure.
This supplies invariance for the locally-closed criterion. It does not prove
constructibility, closed-point transitivity or Milne 17.64 closedness.
-/

open CategoryTheory AlgebraicGeometry TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitTranslations

open AffineOrbitMap

universe u

noncomputable section

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The left action on the whole prime spectrum uses inverse right translation.
It is a named structure, so consumers select this action explicitly. -/
@[instance_reducible] def rationalAction :
    MulAction (WithConv (H →ₐ[R] R)) (PrimeSpectrum A) where
  smul g p := PrimeSpectrum.comap (translationAlgHom (A := A) g⁻¹).toRingHom p
  one_smul p := by
    change PrimeSpectrum.comap (translationAlgHom (A := A) (1⁻¹)).toRingHom p = p
    rw [inv_one, translationAlgHom_one]
    exact congrFun PrimeSpectrum.comap_id p
  mul_smul g h p := by
    change PrimeSpectrum.comap (translationAlgHom (A := A) (g * h)⁻¹).toRingHom p =
      PrimeSpectrum.comap (translationAlgHom (A := A) g⁻¹).toRingHom
        (PrimeSpectrum.comap (translationAlgHom (A := A) h⁻¹).toRingHom p)
    rw [mul_inv_rev, translationAlgHom_mul]
    exact PrimeSpectrum.comap_comp_apply _ _ p

attribute [local instance] rationalAction

/-- The chosen action is the pullback on prime ideals of the translation. -/
theorem smul_eq_comap (g : WithConv (H →ₐ[R] R)) (p : PrimeSpectrum A) :
    g • p = PrimeSpectrum.comap (translationAlgHom (A := A) g⁻¹).toRingHom p := rfl

/-- Each rational translation is continuous in the Zariski topology. -/
theorem continuousTranslations : ContinuousConstSMul (WithConv (H →ₐ[R] R))
    (PrimeSpectrum A) where
  continuous_const_smul g :=
    PrimeSpectrum.continuous_comap (translationAlgHom (A := A) g⁻¹).toRingHom

attribute [local instance] continuousTranslations

/-- This is the full topological image of the scheme morphism. -/
theorem range_orbitMap (x : A →ₐ[R] R) :
    Set.range (orbitMap (H := H) x) =
      Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom) := rfl

/-- Invariance includes every scheme point in the image of the orbit morphism. -/
theorem mapsTo_range (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    Set.MapsTo (fun p : PrimeSpectrum A => g • p)
      (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom))
      (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨PrimeSpectrum.comap
    (TauCeti.HopfAlgebra.rightTranslationAlgHom g⁻¹).toRingHom p, ?_⟩
  change PrimeSpectrum.comap (orbitAlgHom x).toRingHom
    (PrimeSpectrum.comap (TauCeti.HopfAlgebra.rightTranslationAlgHom g⁻¹).toRingHom p) =
      PrimeSpectrum.comap (translationAlgHom (A := A) g⁻¹).toRingHom
        (PrimeSpectrum.comap (orbitAlgHom x).toRingHom p)
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun f : A →ₐ[R] H => PrimeSpectrum.comap f.toRingHom p)
    (orbitAlgHom_comp_translation x g⁻¹).symm

/-- Exact preimage invariance, in the form used by the generic locally-closed theorem. -/
theorem preimage_range (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    (fun p : PrimeSpectrum A => g • p) ⁻¹'
        Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom) =
      Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom) := by
  ext p
  constructor
  · intro hp
    simpa only [inv_smul_smul] using mapsTo_range x g⁻¹ hp
  · intro hp
    exact mapsTo_range x g hp

/-- The full orbit image is invariant also in image form. -/
theorem image_range (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    (fun p : PrimeSpectrum A => g • p) ''
        Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom) =
      Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact mapsTo_range x g hp
  · intro p hp
    exact ⟨g⁻¹ • p, mapsTo_range x g⁻¹ hp, smul_inv_smul g p⟩

/-- Continuity carries full-image invariance to its topological closure. -/
theorem mapsTo_closure_range (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    Set.MapsTo (fun p : PrimeSpectrum A => g • p)
      (closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)))
      (closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom))) := by
  exact (mapsTo_range x g).closure (continuous_const_smul g)

/-- The full orbit closure is invariant under the chosen translations. -/
theorem preimage_closure_range (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    (fun p : PrimeSpectrum A => g • p) ⁻¹'
        closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) =
      closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) := by
  ext p
  constructor
  · intro hp
    simpa only [inv_smul_smul] using mapsTo_closure_range x g⁻¹ hp
  · intro hp
    exact mapsTo_closure_range x g hp

/-- Invariance stated on the literal scheme orbit map, with no point restriction. -/
theorem preimage_range_orbitMap (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    (fun p : PrimeSpectrum A => g • p) ⁻¹' Set.range (orbitMap (H := H) x) =
      Set.range (orbitMap (H := H) x) := by
  exact preimage_range x g

/-- The boundary of the full orbit image is invariant on all scheme points.
Tensor-range stability of its ideal is a separate algebraic obligation. -/
theorem preimage_boundary_orbitMap (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    (fun p : PrimeSpectrum A => g • p) ⁻¹'
        (closure (Set.range (orbitMap (H := H) x)) \ Set.range (orbitMap (H := H) x)) =
      closure (Set.range (orbitMap (H := H) x)) \ Set.range (orbitMap (H := H) x) := by
  change (fun p : PrimeSpectrum A => g • p) ⁻¹'
      (closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) \
        Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) = _
  rw [Set.preimage_sdiff, preimage_closure_range, preimage_range]
  rfl

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitTranslations
