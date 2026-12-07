import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitTranslations
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.Topology.JacobsonSpace
import TauCeti.Topology.Algebra.MulAction.Orbit
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-! # The full affine orbit image is locally closed

The coaction orbit morphism has constructible image. Over an
algebraically closed field, every closed image point lifts to a rational group
point. Rational translations are transitive on these closed points, so the
entire scheme-point image is locally closed and its boundary is closed.
Neither coordinate algebra is assumed reduced. No smoothness, connectedness,
unipotence or characteristic premise is used. Milne 17.64 closedness of the
image and tensor-range stability of the boundary ideal remain separate steps.
-/

open CategoryTheory AlgebraicGeometry TauCeti Topology TopologicalSpace

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitLocallyClosed

open AffineOrbitMap AffineOrbitTranslations

universe u

noncomputable section

section Structure

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The literal orbit morphism commutes with the structural maps to Spec R. -/
theorem orbitMap_toSpec (x : A →ₐ[R] R) :
    orbitMap (H := H) x ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
  rw [orbitMap, ← Spec.map_comp]
  congr 1
  ext r
  exact (orbitAlgHom x).commutes r

/-- Finite type of the acting affine group gives finite type of its orbit map. -/
theorem locallyOfFiniteType_orbitMap [Algebra.FiniteType R H] (x : A →ₐ[R] R) :
    LocallyOfFiniteType (orbitMap (H := H) x) := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R H))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (orbitMap (H := H) x ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [orbitMap_toSpec]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap R A)))

end Structure

section Field

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- Rational images are the kernel points of the translated base-point. -/
theorem orbitMap_kernelPoint (x : A →ₐ[k] k) (g : WithConv (H →ₐ[k] k)) :
    orbitMap x (AlgHom.kernelPoint g.ofConv) =
      AlgHom.kernelPoint (x.comp (translationAlgHom g)) := by
  exact (AlgHom.comap_kernelPoint g.ofConv (orbitAlgHom x)).trans
    (congrArg (AlgHom.kernelPoint (k := k) (H := A))
      (point_comp_orbitAlgHom x g))

attribute [local instance] rationalAction continuousTranslations

/-- The action, selected on the literal scheme-point carrier. -/
local instance schemePointAction :
    MulAction (WithConv (H →ₐ[k] k)) (Spec (CommRingCat.of A)) :=
  rationalAction (R := k) (H := H) (A := A)

/-- The continuity proof on the same literal scheme-point carrier. -/
local instance schemePointContinuousTranslations :
    ContinuousConstSMul (WithConv (H →ₐ[k] k)) (Spec (CommRingCat.of A)) :=
  continuousTranslations (R := k) (H := H) (A := A)

/-- The selected left action is inverse right multiplication on rational orbit images. -/
theorem smul_orbitMap_kernelPoint (x : A →ₐ[k] k)
    (g h : WithConv (H →ₐ[k] k)) :
    g • orbitMap x (AlgHom.kernelPoint h.ofConv) =
      orbitMap x (AlgHom.kernelPoint (h * g⁻¹).ofConv) := by
  calc
    _ = g • AlgHom.kernelPoint (x.comp (translationAlgHom h)) :=
      congrArg (fun p : Spec (CommRingCat.of A) => g • p) (orbitMap_kernelPoint x h)
    _ = AlgHom.kernelPoint
        ((x.comp (translationAlgHom h)).comp (translationAlgHom g⁻¹)) :=
      AlgHom.comap_kernelPoint
        (x.comp (translationAlgHom h)) (translationAlgHom (A := A) g⁻¹)
    _ = AlgHom.kernelPoint (x.comp (translationAlgHom (h * g⁻¹))) := by
      congr 1
      rw [translationAlgHom_mul, AlgHom.comp_assoc]
    _ = _ := (orbitMap_kernelPoint x (h * g⁻¹)).symm

variable [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- Chevalley's theorem gives constructibility of the full scheme-point orbit image. -/
theorem isConstructible_range_orbitMap (x : A →ₐ[k] k) :
    IsConstructible (Set.range (orbitMap (H := H) x)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := locallyOfFiniteType_orbitMap (H := H) x
  have : QuasiCompact (orbitMap (H := H) x) := by
    unfold orbitMap
    infer_instance
  simpa only [Set.image_univ] using
    (orbitMap (H := H) x).isConstructible_image IsConstructible.univ

variable [IsAlgClosed k]

omit [Algebra.FiniteType k A] in
/-- Closed points of the full image are exactly images of rational group points.
The closed lift is obtained in a nonempty closed fibre, with no reducedness premise. -/
theorem range_rationalOrbit_eq_range_inter_closedPoints (x : A →ₐ[k] k) :
    Set.range (fun g : WithConv (H →ₐ[k] k) =>
      orbitMap x (AlgHom.kernelPoint g.ofConv)) =
        Set.range (orbitMap (H := H) x) ∩ closedPoints (Spec (CommRingCat.of A)) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨AlgHom.kernelPoint g.ofConv, rfl⟩, ?_⟩
    change IsClosed {orbitMap x (AlgHom.kernelPoint g.ofConv)}
    exact (orbitMap_kernelPoint x g).symm ▸
      (x.comp (translationAlgHom g)).isClosed_singleton_kernelPoint
  · rintro ⟨hy, hyclosed⟩
    have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k)
    have : JacobsonSpace (Spec (CommRingCat.of H)) := by
      change JacobsonSpace (PrimeSpectrum H)
      infer_instance
    obtain ⟨p, hpclosed, hp⟩ :=
      (orbitMap (H := H) x).continuous.exists_isClosed_singleton_of_mem_range
        (show IsClosed {y} from hyclosed).isLocallyClosed hy
    obtain ⟨g, hg⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := k) p hpclosed
    exact ⟨WithConv.toConv g, by simpa only [hg] using hp⟩

omit [Algebra.FiniteType k A] in
/-- An explicit rational group point above any closed point of the full image. -/
theorem exists_rational_lift_of_mem_range_closedPoints (x : A →ₐ[k] k)
    {y : Spec (CommRingCat.of A)} (hy : y ∈ Set.range (orbitMap (H := H) x))
    (hyclosed : IsClosed {y}) :
    ∃ g : WithConv (H →ₐ[k] k), orbitMap x (AlgHom.kernelPoint g.ofConv) = y := by
  have hmem : y ∈ Set.range (fun g : WithConv (H →ₐ[k] k) =>
      orbitMap x (AlgHom.kernelPoint g.ofConv)) := by
    rw [range_rationalOrbit_eq_range_inter_closedPoints]
    exact ⟨hy, hyclosed⟩
  exact hmem

omit [Algebra.FiniteType k A] in
/-- Inverse rational translations are transitive on the closed image points.
No transitivity on nonclosed scheme points is asserted. -/
theorem exists_smul_eq_of_mem_range_inter_closedPoints (x : A →ₐ[k] k)
    {y z : Spec (CommRingCat.of A)}
    (hy : y ∈ Set.range (orbitMap (H := H) x) ∩ closedPoints (Spec (CommRingCat.of A)))
    (hz : z ∈ Set.range (orbitMap (H := H) x) ∩ closedPoints (Spec (CommRingCat.of A))) :
    ∃ g : WithConv (H →ₐ[k] k), g • y = z := by
  obtain ⟨g, hg⟩ := exists_rational_lift_of_mem_range_closedPoints (H := H) x hy.1 hy.2
  obtain ⟨h, hh⟩ := exists_rational_lift_of_mem_range_closedPoints (H := H) x hz.1 hz.2
  subst y
  subst z
  refine ⟨h⁻¹ * g, ?_⟩
  erw [smul_orbitMap_kernelPoint]
  simp [mul_inv_rev, ← mul_assoc]

/-- The full topological image of the affine orbit morphism is locally closed. -/
theorem isLocallyClosed_range_orbitMap (x : A →ₐ[k] k) :
    IsLocallyClosed (Set.range (orbitMap (H := H) x)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (CommRingCat.of A)) := by
    change JacobsonSpace (PrimeSpectrum A)
    infer_instance
  apply TauCeti.isLocallyClosed_of_isConstructible_of_closedPoints_transitive
    (G := WithConv (H →ₐ[k] k)) (isConstructible_range_orbitMap (H := H) x)
  · exact preimage_range_orbitMap (H := H) x
  · intro y hy z hz
    exact exists_smul_eq_of_mem_range_inter_closedPoints x hy hz

/-- The boundary of the full affine orbit image is closed as a set of all scheme points. -/
theorem isClosed_boundary_orbitMap (x : A →ₐ[k] k) :
    IsClosed (closure (Set.range (orbitMap (H := H) x)) \
      Set.range (orbitMap (H := H) x)) :=
  isOpen_compl_iff.mp (isLocallyClosed_range_orbitMap (H := H) x).isOpen_coborder

end Field

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitLocallyClosed
