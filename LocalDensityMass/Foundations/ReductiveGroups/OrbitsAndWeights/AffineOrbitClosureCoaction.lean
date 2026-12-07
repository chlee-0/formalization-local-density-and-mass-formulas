import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineOrbitMap
import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # The coaction on the affine orbit closure algebra

The orbit coordinate q_x is a comodule morphism. Over a field its
kernel ideal is a subcomodule by tensor exactness. The quotient
comodule therefore supplies a coaction on the A/ker(q_x).
No finiteness, algebraic closedness, reducedness or characteristic hypothesis
is needed for descent. Reducedness of H is used only for reducedness of the
quotient and radicality of the kernel. Boundary-ideal stability and Milne
17.64 closedness remain separate obligations.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitClosureCoaction

open AffineOrbitMap

universe u

noncomputable section

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The orbit coordinate, as a morphism to the regular comodule. -/
def orbitComoduleHom (x : A →ₐ[k] k) : Comodule.Hom k H A H where
  toLinearMap := (orbitAlgHom (H := H) x).toLinearMap
  map_coact := by
    ext a
    exact orbitAlgHom_coact x a

/-- The kernel ideal with its derived subcomodule structure.
Its carrier is the ideal restricted to the base field. -/
def kernelSubcomodule (x : A →ₐ[k] k) : Subcomodule k H A := by
  let : Module.Free k H := Module.Free.of_divisionRing k H
  let : Module.Flat k H := Module.Flat.of_free
  let N := Comodule.Hom.ker (orbitComoduleHom (H := H) x)
  have hN : N.carrier = (RingHom.ker (orbitAlgHom (H := H) x).toRingHom).restrictScalars k := by
    ext a
    exact Comodule.Hom.mem_ker
  refine { carrier := (RingHom.ker (orbitAlgHom (H := H) x).toRingHom).restrictScalars k
           coact_mem' := ?_ }
  intro a ha
  have haN : a ∈ N := by
    change a ∈ N.carrier
    rw [hN]
    exact ha
  have h := N.coact_mem haN
  change Comodule.coact (R := k) (C := H) a ∈
    LinearMap.range (TensorProduct.map N.carrier.subtype (LinearMap.id : H →ₗ[k] H)) at h
  rw [hN] at h
  exact h

/-- The subcomodule uses exactly the whole kernel ideal. -/
theorem kernelSubcomodule_carrier (x : A →ₐ[k] k) :
    (kernelSubcomodule (H := H) x).carrier =
      (RingHom.ker (orbitAlgHom (H := H) x).toRingHom).restrictScalars k := rfl

/-- The quotient comodule on the ideal quotient, with its usual k-module. -/
@[instance_reducible] def quotientComodule (x : A →ₐ[k] k) :
    Comodule k H (A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) :=
  Subcomodule.instComoduleQuotient (kernelSubcomodule (H := H) x)

/-- The descended coaction evaluated on a quotient representative. -/
theorem coact_mk (x : A →ₐ[k] k) (a : A) :
    letI := quotientComodule (H := H) x
    Comodule.coact (R := k) (C := H)
        (Ideal.Quotient.mk (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) a) =
      Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ k (RingHom.ker (orbitAlgHom (H := H) x).toRingHom))
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
  exact Subcomodule.quotientCoact_mk (kernelSubcomodule (H := H) x) a

/-- The descended quotient coaction is unital and multiplicative, hence is the
comodule-algebra structure needed by the invariant-ideal argument. -/
@[instance_reducible] def quotientComoduleAlgebra (x : A →ₐ[k] k) :
    ComoduleAlgebra k H (A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) where
  __ := quotientComodule (H := H) x
  coact_one := by
    simpa only [map_one, ComoduleAlgebra.coact_one] using coact_mk (H := H) x 1
  coact_mul := by
    intro b c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, coact_mk, coact_mk, coact_mk, ComoduleAlgebra.coact_mul, map_mul]

/-- The projection to the whole orbit-kernel quotient. -/
def quotientMap (x : A →ₐ[k] k) :
    A →ₐ[k] A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom :=
  Ideal.Quotient.mkₐ k _

/-- The quotient projection is surjective. -/
theorem quotientMap_surjective (x : A →ₐ[k] k) :
    Function.Surjective (quotientMap (H := H) x) := Ideal.Quotient.mk_surjective

/-- The orbit coordinate factors through an injective quotient algebra map. -/
def embedding (x : A →ₐ[k] k) :
    A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom →ₐ[k] H :=
  Ideal.kerLiftAlg (orbitAlgHom (H := H) x)

/-- Evaluation of the quotient embedding on a quotient class. -/
@[simp] theorem embedding_mk (x : A →ₐ[k] k) (a : A) :
    embedding x (Ideal.Quotient.mk (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) a) =
      orbitAlgHom x a := rfl

/-- The factor through the quotient is injective without a reducedness premise. -/
theorem embedding_injective (x : A →ₐ[k] k) : Function.Injective (embedding (H := H) x) :=
  Ideal.kerLiftAlg_injective _

/-- The factorization retains the orbit coordinate. -/
theorem embedding_comp_quotientMap (x : A →ₐ[k] k) :
    (embedding (H := H) x).comp (quotientMap x) = orbitAlgHom x := by
  ext a
  rfl

/-- The factorization as an equality of affine scheme morphisms. -/
theorem orbitMap_factor (x : A →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom (embedding (H := H) x).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (quotientMap (H := H) x).toRingHom) = orbitMap x := by
  rw [← Spec.map_comp, orbitMap]
  exact congrArg (fun f : A →ₐ[k] H => Spec.map (CommRingCat.ofHom f.toRingHom))
    (embedding_comp_quotientMap x)

/-- The full orbit-image closure is the zero locus of the literal orbit kernel. -/
theorem closure_range_orbitMap (x : A →ₐ[k] k) :
    closure (Set.range (orbitMap (H := H) x)) =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) := by
  change closure (Set.range (PrimeSpectrum.comap (orbitAlgHom (H := H) x).toRingHom)) = _
  exact PrimeSpectrum.closure_range_comap _

/-- The literal quotient scheme maps as a closed embedded subspace into Spec A. -/
theorem quotientMap_closedEmbedding (x : A →ₐ[k] k) :
    Topology.IsClosedEmbedding
      (Spec.map (CommRingCat.ofHom (quotientMap (H := H) x).toRingHom)) := by
  change Topology.IsClosedEmbedding (PrimeSpectrum.comap (quotientMap (H := H) x).toRingHom)
  exact PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ (quotientMap_surjective x)

/-- The quotient scheme has exactly the full topological orbit closure as its image. -/
theorem range_quotientMap_eq_closure_range_orbitMap (x : A →ₐ[k] k) :
    Set.range (Spec.map (CommRingCat.ofHom (quotientMap (H := H) x).toRingHom)) =
      closure (Set.range (orbitMap (H := H) x)) := by
  rw [closure_range_orbitMap]
  change Set.range (PrimeSpectrum.comap (quotientMap (H := H) x).toRingHom) = _
  rw [range_comap_of_surjective _ _ (quotientMap_surjective (H := H) x)]
  change PrimeSpectrum.zeroLocus (R := A) (RingHom.ker (Ideal.Quotient.mk
    (RingHom.ker (orbitAlgHom (H := H) x).toRingHom)) : Set A) = _
  rw [Ideal.mk_ker]

/-- The quotient injection respects the descended coaction and comultiplication. -/
theorem embedding_coact (x : A →ₐ[k] k)
    (b : A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) :
    letI := quotientComoduleAlgebra (H := H) x
    TensorProduct.map (embedding x).toLinearMap (LinearMap.id : H →ₗ[k] H)
        (Comodule.coact (R := k) (C := H) b) = Coalgebra.comul (embedding x b) := by
  let := quotientComoduleAlgebra (H := H) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [coact_mk, embedding_mk]
  change TensorProduct.map (embedding x).toLinearMap (LinearMap.id : H →ₗ[k] H)
    (TensorProduct.map (quotientMap x).toLinearMap (LinearMap.id : H →ₗ[k] H)
      (Comodule.coact (R := k) (C := H) a)) = _
  have hcomp : (embedding x).toLinearMap.comp (quotientMap x).toLinearMap =
      (orbitAlgHom (H := H) x).toLinearMap := by
    ext a
    rfl
  rw [TensorProduct.map_map, hcomp, LinearMap.id_comp]
  exact orbitAlgHom_coact x a

/-- The base-point descended to the quotient. -/
def basePoint (x : A →ₐ[k] k) :
    A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom →ₐ[k] k :=
  (Bialgebra.counitAlgHom k H).comp (embedding x)

/-- The quotient base point is the x on representatives. -/
@[simp] theorem basePoint_mk (x : A →ₐ[k] k) (a : A) :
    basePoint x (Ideal.Quotient.mk (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) a) = x a :=
  DFunLike.congr_fun (counit_comp_orbitAlgHom (H := H) x) a

/-- The quotient injection is the orbit coordinate for its descended action and point. -/
theorem embedding_eq_orbitAlgHom (x : A →ₐ[k] k) :
    letI := quotientComoduleAlgebra (H := H) x
    embedding x = orbitAlgHom (H := H) (basePoint x) := by
  let := quotientComoduleAlgebra (H := H) x
  ext b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [embedding_mk]
  change orbitAlgHom x a = evalTensor (basePoint (H := H) x)
    (Comodule.coact (R := k) (C := H)
      (Ideal.Quotient.mk (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) a))
  rw [coact_mk]
  change evalTensor x (Comodule.coact (R := k) (C := H) a) = _
  generalize Comodule.coact (R := k) (C := H) a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a h =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, evalTensor_tmul]
    change x a • h = basePoint x
      (Ideal.Quotient.mk (RingHom.ker (orbitAlgHom (H := H) x).toRingHom) a) • h
    rw [basePoint_mk]

/-- The exact scalar pullback for an invariant of the descended quotient action. -/
theorem embedding_of_invariant (x : A →ₐ[k] k)
    (b : A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) :
    letI := quotientComoduleAlgebra (H := H) x
    Comodule.coact (R := k) (C := H) b = b ⊗ₜ[k] (1 : H) →
      embedding x b = algebraMap k H (basePoint x b) := by
  let := quotientComoduleAlgebra (H := H) x
  intro hb
  rw [embedding_eq_orbitAlgHom]
  exact orbitAlgHom_of_invariant (basePoint (H := H) x) hb

/-- An invariant is its scalar value already in the quotient algebra. -/
theorem invariant_eq_scalar (x : A →ₐ[k] k)
    (b : A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) :
    letI := quotientComoduleAlgebra (H := H) x
    Comodule.coact (R := k) (C := H) b = b ⊗ₜ[k] (1 : H) →
      b = algebraMap k _ (basePoint x b) := by
  let := quotientComoduleAlgebra (H := H) x
  intro hb
  apply embedding_injective (H := H) x
  exact (embedding_of_invariant x b hb).trans
    ((embedding x).commutes (basePoint x b)).symm

/-- Only this reducedness conclusion needs reduced H; descent itself does not. -/
theorem quotient_isReduced [IsReduced H] (x : A →ₐ[k] k) :
    IsReduced (A ⧸ RingHom.ker (orbitAlgHom (H := H) x).toRingHom) :=
  isReduced_of_injective (embedding x) (embedding_injective x)

/-- For reduced H the orbit kernel is radical, with no reducedness on A. -/
theorem kernel_isRadical [IsReduced H] (x : A →ₐ[k] k) :
    (RingHom.ker (orbitAlgHom (H := H) x).toRingHom).IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced _).mpr (quotient_isReduced x)

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitClosureCoaction
