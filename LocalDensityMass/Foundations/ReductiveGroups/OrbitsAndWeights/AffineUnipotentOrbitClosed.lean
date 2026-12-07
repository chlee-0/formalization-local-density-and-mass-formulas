import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitLocallyClosed
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitBoundaryIdeal
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.UnipotentInvariantIdeal

/-! # Milne 17.64: the full image of an affine unipotent orbit is closed

Let `B = A/ker(q_x)` carry the descended coaction and the base point of the orbit. The orbit
image in `Spec B` is dense and locally closed, so its boundary is proper and closed. The
boundary ideal is stable under the coaction. By the unipotent invariant vector theorem it
contains a nonzero invariant, which is the scalar given by its value at the base point. This
scalar is a unit, so the boundary is empty. The orbit is therefore all of `Spec B`, which is
closed in `Spec A`.

The proof uses a reduced finite-type Hopf algebra whose rational points are unipotent over an
algebraically closed field. It allows all characteristics and possibly nonreduced `A`.
Milne 17.65 uses the affine closed-orbit result via stable affine charts.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineUnipotentOrbitClosed

open AffineOrbitMap AffineOrbitBoundaryIdeal

universe u
noncomputable section

/-- A proper closed subset of an affine spectrum has a nonzero vanishing ideal. -/
theorem vanishingIdeal_ne_bot_of_isClosed {R : Type u} [CommRing R]
    (S : Set (PrimeSpectrum R)) (hS : IsClosed S) (p : PrimeSpectrum R) (hp : p ∉ S) :
    PrimeSpectrum.vanishingIdeal S ≠ ⊥ := by
  intro hzero
  have heq : S = Set.univ := by
    calc
      S = closure S := hS.closure_eq.symm
      _ = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal S : Set R) :=
        (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure S).symm
      _ = Set.univ := by rw [hzero, PrimeSpectrum.zeroLocus_bot]
  exact hp (heq ▸ Set.mem_univ p)

/-- An ideal containing a nonzero scalar over a field contains a unit. -/
theorem ideal_eq_top_of_nonzero_scalar {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (I : Ideal B) {c : k} (hc : c ≠ 0) (hI : algebraMap k B c ∈ I) : I = ⊤ := by
  exact I.eq_top_of_isUnit_mem hI ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k B))

/-- A dense subset with empty literal boundary is the whole space. -/
theorem range_eq_univ_of_dense_boundary_empty {X : Type u} [TopologicalSpace X]
    (S : Set X) (hd : closure S = Set.univ) (hb : closure S \ S = ∅) : S = Set.univ := by
  have h : closure S ⊆ S := Set.sdiff_eq_empty.mp hb
  rw [hd] at h
  exact Set.univ_subset_iff.mp h

/-- A surjective first map does not change the full range of the second map. -/
theorem isClosed_range_comp_of_surjective {X Y Z : Type u} [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (hf : Function.Surjective f)
    (hg : IsClosed (Set.range g)) : IsClosed (Set.range (g ∘ f)) := by
  rwa [Set.range_comp, Set.range_eq_univ.mpr hf, Set.image_univ]

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The base point lies in the full image of its orbit morphism. -/
theorem basePoint_mem_range_orbitMap (x : A →ₐ[k] k) :
    AlgHom.kernelPoint x ∈ Set.range (orbitMap (H := H) x) := by
  refine ⟨AlgHom.kernelPoint ((1 : WithConv (H →ₐ[k] k)).ofConv), ?_⟩
  simpa only [translationAlgHom_one, AlgHom.comp_id] using
    AffineOrbitLocallyClosed.orbitMap_kernelPoint x (1 : WithConv (H →ₐ[k] k))

/-- The orbit in the kernel quotient is dense, by the injective qbar. -/
theorem quotient_orbit_dense (x : A →ₐ[k] k) :
    letI := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
    closure (Set.range (orbitMap (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x))) =
      Set.univ := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  let B := A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom
  change closure (Set.range (PrimeSpectrum.comap
    (orbitAlgHom (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x)).toRingHom)) =
      (Set.univ : Set (PrimeSpectrum B))
  rw [PrimeSpectrum.closure_range_comap]
  have hinj : Function.Injective
      (orbitAlgHom (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x)) := by
    rw [← AffineOrbitClosureCoaction.embedding_eq_orbitAlgHom (H := H) x]
    exact AffineOrbitClosureCoaction.embedding_injective x
  have hker : RingHom.ker
      (orbitAlgHom (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x)).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hinj
  rw [hker, PrimeSpectrum.zeroLocus_bot]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- The literal full orbit boundary is proper and closed, so its ideal is nonzero. -/
theorem boundaryIdeal_ne_bot (x : A →ₐ[k] k) : boundaryIdeal (H := H) x ≠ ⊥ := by
  exact vanishingIdeal_ne_bot_of_isClosed (boundary (H := H) x)
    (AffineOrbitLocallyClosed.isClosed_boundary_orbitMap x)
    (AlgHom.kernelPoint x) (fun hp => hp.2 (basePoint_mem_range_orbitMap x))

/-- A nonzero element in the boundary ideal, with no caller witness. -/
theorem exists_mem_boundaryIdeal_ne_zero (x : A →ₐ[k] k) :
    ∃ f ∈ boundaryIdeal (H := H) x, f ≠ 0 :=
  (Submodule.ne_bot_iff _).mp (boundaryIdeal_ne_bot x)

variable [IsReduced H]

/-- Unipotent invariant vector theorem and the quotient scalar identity force the quotient boundary empty. -/
theorem quotient_boundary_empty
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) (x : A →ₐ[k] k) :
    letI := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
    boundary (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x) = ∅ := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  let B := A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom
  let xb : B →ₐ[k] k := AffineOrbitClosureCoaction.basePoint (H := H) x
  obtain ⟨f, hfI, hf⟩ := exists_mem_boundaryIdeal_ne_zero (H := H) xb
  have hfsub : f ∈ boundarySubcomodule (H := H) xb := hfI
  obtain ⟨v, hvsub, hv0, hinv⟩ :=
    exists_fixed_mem_subcomodule (k := k) (H := H) (M := B) hH (boundarySubcomodule (H := H) xb) hfsub hf
  have hvI : v ∈ boundaryIdeal (H := H) xb := hvsub
  have hscalar : v = algebraMap k B (xb v) :=
    AffineOrbitClosureCoaction.invariant_eq_scalar (H := H) x v hinv
  have hc : xb v ≠ 0 := by
    intro hc
    apply hv0
    simpa only [hc, map_zero] using hscalar
  have htop : boundaryIdeal (H := H) xb = ⊤ :=
    ideal_eq_top_of_nonzero_scalar _ hc (hscalar ▸ hvI)
  exact PrimeSpectrum.vanishingIdeal_eq_top_iff.mp htop

/-- The orbit morphism on the quotient is surjective on all scheme points. -/
theorem quotient_orbit_surjective
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) (x : A →ₐ[k] k) :
    letI := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
    Function.Surjective (orbitMap (H := H) (AffineOrbitClosureCoaction.basePoint (H := H) x)) := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  exact Set.range_eq_univ.mp (range_eq_univ_of_dense_boundary_empty _
    (quotient_orbit_dense (H := H) x) (quotient_boundary_empty (H := H) hH x))

/-- **Milne 17.64**: closedness of the full image of the coaction orbit map.
The algebra A may be nonreduced. No caller geometric certificate is used. -/
theorem isClosed_range_orbitMap
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g) (x : A →ₐ[k] k) :
    IsClosed (Set.range (orbitMap (H := H) x)) := by
  let := AffineOrbitClosureCoaction.quotientComoduleAlgebra (H := H) x
  have hsurj : Function.Surjective
      (Spec.map (CommRingCat.ofHom (AffineOrbitClosureCoaction.embedding (H := H) x).toRingHom)) := by
    rw [AffineOrbitClosureCoaction.embedding_eq_orbitAlgHom (H := H) x]
    exact quotient_orbit_surjective (H := H) hH x
  rw [← AffineOrbitClosureCoaction.orbitMap_factor (H := H) x]
  change IsClosed (Set.range ((Spec.map (CommRingCat.ofHom
    (AffineOrbitClosureCoaction.quotientMap (H := H) x).toRingHom)) ∘
      (Spec.map (CommRingCat.ofHom (AffineOrbitClosureCoaction.embedding (H := H) x).toRingHom))))
  exact isClosed_range_comp_of_surjective _ _ hsurj
    (AffineOrbitClosureCoaction.quotientMap_closedEmbedding (H := H) x).isClosed_range

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineUnipotentOrbitClosed
