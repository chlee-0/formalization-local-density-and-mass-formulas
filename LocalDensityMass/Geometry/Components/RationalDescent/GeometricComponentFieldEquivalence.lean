import LocalDensityMass.Foundations.FlatDescent.GeometricIdempotentDescent
import LocalDensityMass.Geometry.Components.ComponentSchemes.ClopenComponentEquivalenceCore

/-! Prime-comap connected-component equivalence after arbitrary extension
of an algebraically closed base. Field prime surjectivity/noetherian finite
components/proved whole clopen descent provide all inputs, without certificates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace LocalDensityMass.GeometricComponentField
universe u
variable {k K R : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [Algebra k R]

def primeMap : PrimeSpectrum (K ⊗[k] R) → PrimeSpectrum R :=
  PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom

theorem primeMap_continuous : Continuous (primeMap (k := k) (K := K) (R := R)) :=
  PrimeSpectrum.continuous_comap _

/-- ALL prime-surjectivity comes from the true scalar field pullback. -/
theorem primeMap_surjective : Function.Surjective (primeMap (k := k) (K := K) (R := R)) := by
  letI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨fun p => ⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum K), Subsingleton.elim _ _⟩⟩
  haveI : Surjective (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom)) := by
    have he : (pullbackSpecIso k K R).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          (Spec.map (CommRingCat.ofHom (algebraMap k R))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom) :=
      pullbackSpecIso_inv_snd k K R
    rw [← he]
    infer_instance
  exact (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom)).surjective

/-- A literal prime spectrum has finitely many components by genuine noetherianity. -/
theorem primeComponents_finite [IsNoetherianRing R] : Finite (ConnectedComponents (PrimeSpectrum R)) :=
  scheme_connectedComponents_finite (Spec (.of R))

variable [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Same old ring derives component finiteness from finite type. -/
theorem originalComponents_finite (k : Type u) [Field k] [Algebra k R] [Algebra.FiniteType k R] : Finite (ConnectedComponents (PrimeSpectrum R)) := by
  letI := Algebra.FiniteType.isNoetherianRing k R
  exact primeComponents_finite (R := R)

omit [IsAlgClosed k] in
/-- Entire extended ring is genuinely finite type/noetherian, including nonreduced rings. -/
theorem extendedComponents_finite : Finite (ConnectedComponents (PrimeSpectrum (K ⊗[k] R))) := by
  letI := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] R)
  exact primeComponents_finite (R := K ⊗[k] R)

/-- All clopens descend along same prime map. -/
theorem clopen_preimage (V : Clopens (PrimeSpectrum (K ⊗[k] R))) :
    ∃ U : Clopens (PrimeSpectrum R), primeMap (k := k) (K := K) ⁻¹' (U : Set (PrimeSpectrum R)) = (V : Set (PrimeSpectrum (K ⊗[k] R))) := by
  obtain ⟨U, hU, _⟩ := GeometricIdempotent.clopen_preimage_existsUnique (k := k) (K := K) (R := R) V
  refine ⟨U, ?_⟩
  exact congrArg (fun O : Opens (PrimeSpectrum (K ⊗[k] R)) => O.carrier) hU

/-- Full component equivalence, with no connectedness or field-change input. -/
def equivalence : ConnectedComponents (PrimeSpectrum (K ⊗[k] R)) ≃ ConnectedComponents (PrimeSpectrum R) := by
  letI := originalComponents_finite (k := k) (R := R)
  letI := extendedComponents_finite (k := k) (K := K) (R := R)
  exact ClopenComponents.equivalence primeMap primeMap_continuous primeMap_surjective clopen_preimage

/-- Every extended prime retains its component class. -/
theorem equivalence_mk (p : PrimeSpectrum (K ⊗[k] R)) :
    equivalence (k := k) (K := K) (ConnectedComponents.mk p) =
      ConnectedComponents.mk (primeMap (k := k) (K := K) p) := rfl

/-- Same entire equivalence respects the finite quotient topologies. -/
def homeomorphism : ConnectedComponents (PrimeSpectrum (K ⊗[k] R)) ≃ₜ ConnectedComponents (PrimeSpectrum R) := by
  letI := originalComponents_finite (k := k) (R := R)
  letI := extendedComponents_finite (k := k) (K := K) (R := R)
  exact ClopenComponents.homeomorphism primeMap primeMap_continuous primeMap_surjective clopen_preimage

end LocalDensityMass.GeometricComponentField
