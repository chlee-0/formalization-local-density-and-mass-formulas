import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitTranslations
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitClosureCoaction
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation

/-! # Tensor stability of the affine orbit-boundary ideal

The boundary is taken in the
FULL prime-spectrum image of the native-coaction orbit morphism.
Its vanishing ideal is stable under rational pullback translations, using
the inverse LEFT action on prime ideals. The endOfPoint on
1 tensor a is 1 tensor translation(a). Over an algebraically closed field,
reduced finite-type H then gives tensor stability by point separation.
There is no finite-type or reducedness assumption on A, no characteristic
or unipotence premise.

The boundary ideal and subcomodule are taken for the
orbit-kernel quotient of orbit closure coaction with its descended coaction and base point.
This gives the boundary stability step for Milne 17.64, using TauCeti's
point-separation theorem in `Algebra/Coalgebra/Subcomodule/PointSeparation.lean`
(Apache-2.0).
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitBoundaryIdeal

open AffineOrbitMap AffineOrbitTranslations

universe u
noncomputable section

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The boundary of the full image of the scheme morphism. -/
def boundary (x : A →ₐ[k] k) : Set (PrimeSpectrum A) :=
  closure (Set.range (orbitMap (H := H) x)) \ Set.range (orbitMap (H := H) x)

/-- The literal vanishing ideal of the full orbit boundary. -/
def boundaryIdeal (x : A →ₐ[k] k) : Ideal A :=
  PrimeSpectrum.vanishingIdeal (boundary (H := H) x)

attribute [local instance] rationalAction

/-- Rational pullback translation preserves the boundary ideal.
The inverse in the chosen left action is accounted for explicitly. -/
theorem translation_mem_boundaryIdeal (x : A →ₐ[k] k)
    (g : WithConv (H →ₐ[k] k)) {a : A} (ha : a ∈ boundaryIdeal (H := H) x) :
    translationAlgHom g a ∈ boundaryIdeal (H := H) x := by
  apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
  intro p hp
  have hp' : g⁻¹ • p ∈ boundary (H := H) x := by
    change p ∈ (fun q : PrimeSpectrum A => g⁻¹ • q) ⁻¹' boundary (H := H) x
    rw [show (fun q : PrimeSpectrum A => g⁻¹ • q) ⁻¹' boundary (H := H) x =
      boundary (H := H) x from preimage_boundary_orbitMap x g⁻¹]
    exact hp
  have hmem := (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha (g⁻¹ • p) hp'
  change translationAlgHom (g⁻¹)⁻¹ a ∈ p.asIdeal at hmem
  simpa only [inv_inv] using hmem

/-- The scalar-extended point action is the rational translation.
No finite-dimensionality or point-separation hypothesis is needed here. -/
theorem endOfPoint_one_tmul (g : H →ₐ[k] k) (a : A) :
    Comodule.endOfPoint A g (1 ⊗ₜ[k] a) =
      1 ⊗ₜ[k] translationAlgHom (A := A) (WithConv.toConv g) a := by
  rw [Comodule.endOfPoint_tmul, one_smul]
  change TensorProduct.comm k A k
      (LinearMap.lTensor A g.toLinearMap (Comodule.coact (R := k) (C := H) a)) =
    1 ⊗ₜ[k] (Algebra.TensorProduct.productMap (AlgHom.id k A)
      ((Algebra.ofId k A).comp g)) (Comodule.coact (R := k) (C := H) a)
  generalize Comodule.coact (R := k) (C := H) a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, TensorProduct.tmul_add, ht, hs]
  | tmul b h =>
    apply (TensorProduct.lid k A).injective
    simp [Algebra.smul_def, mul_comm]

/-- Every k-point preserves the scalar extension of the boundary ideal. -/
theorem boundaryIdeal_endOfPoint (x : A →ₐ[k] k) (g : H →ₐ[k] k)
    {a : A} (ha : a ∈ boundaryIdeal (H := H) x) :
    Comodule.endOfPoint A g (1 ⊗ₜ[k] a) ∈
      ((boundaryIdeal (H := H) x).restrictScalars k).baseChange k := by
  rw [endOfPoint_one_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem _
    (translation_mem_boundaryIdeal x (WithConv.toConv g) ha)

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

/-- Point separation upgrades the derived rational stability to tensor stability.
Reducedness and finite type belong only to the coefficient Hopf algebra H. -/
theorem boundaryIdeal_coact_mem (x : A →ₐ[k] k) {a : A}
    (ha : a ∈ boundaryIdeal (H := H) x) :
    Comodule.coact (R := k) (C := H) a ∈ LinearMap.range
      (TensorProduct.map ((boundaryIdeal (H := H) x).restrictScalars k).subtype
        (LinearMap.id : H →ₗ[k] H)) := by
  exact Submodule.coact_mem_range_of_forall_endOfPoint_tmul_mem_baseChange
    (K := k) ((boundaryIdeal (H := H) x).restrictScalars k)
    (fun g _ ha => boundaryIdeal_endOfPoint x g ha) ha

/-- The derived subcomodule on the boundary ideal. -/
def boundarySubcomodule (x : A →ₐ[k] k) : Subcomodule k H A :=
  Subcomodule.ofSubmodule ((boundaryIdeal (H := H) x).restrictScalars k)
    (fun _ ha => boundaryIdeal_coact_mem x ha)

/-- The underlying submodule is exactly the boundary ideal. -/
theorem boundarySubcomodule_carrier (x : A →ₐ[k] k) :
    (boundarySubcomodule (H := H) x).carrier =
      (boundaryIdeal (H := H) x).restrictScalars k := rfl

/-- The same ideal on the literal orbit-kernel quotient with its descended action. -/
def quotientBoundaryIdeal (x : A →ₐ[k] k) :
    Ideal (A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  exact boundaryIdeal (H := H) (AffineOrbitClosureCoaction.basePoint x)

/-- Tensor stability on that literal quotient is derived, not a caller premise. -/
def quotientBoundarySubcomodule (x : A →ₐ[k] k) :
    letI := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
    Subcomodule k H (A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  exact boundarySubcomodule (H := H) (AffineOrbitClosureCoaction.basePoint x)

/-- The quotient subcomodule has exactly the literal quotient boundary ideal as carrier. -/
theorem quotientBoundarySubcomodule_carrier (x : A →ₐ[k] k) :
    letI := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
    (quotientBoundarySubcomodule (H := H) x).carrier =
      (quotientBoundaryIdeal (H := H) x).restrictScalars k := rfl

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitBoundaryIdeal
