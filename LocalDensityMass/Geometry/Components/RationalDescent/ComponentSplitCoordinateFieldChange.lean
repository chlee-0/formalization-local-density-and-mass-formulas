import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctionReindex
import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentUniversal
import LocalDensityMass.Geometry.Components.RationalDescent.GeometricComponentFieldEquivalence

/-! Whole component idempotents and split coordinates retain the scalar
extension and class reindexing. No reducedness or coordinate certificate. -/
noncomputable section
open TopologicalSpace Topology CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.ComponentSplitField
universe u
variable {k K R C C' : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [Algebra k R] [TopologicalSpace C] [DiscreteTopology C]
  [TopologicalSpace C'] [DiscreteTopology C']
variable (q : PrimeSpectrum R → C) (hq : Continuous q)
  (q' : PrimeSpectrum (K ⊗[k] R) → C') (hq' : Continuous q') (e : C' ≃ C)

/-- Entire component idempotents are the old scalar inclusions. -/
theorem idempotent_eq
    (h : ∀ p, e (q' p) = q (GeometricComponentField.primeMap (k := k) (K := K) p))
    (c : C') :
    FiniteComponentIdempotents.idempotent q' hq' c =
      Algebra.TensorProduct.includeRight (R := k) (A := K)
        (FiniteComponentIdempotents.idempotent q hq (e c)) := by
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem
    (FiniteComponentIdempotents.idempotent_idem q' hq' c)
    ((FiniteComponentIdempotents.idempotent_idem q hq (e c)).map
      Algebra.TensorProduct.includeRight)
  ext p
  change FiniteComponentIdempotents.idempotent q' hq' c ∉ p.asIdeal ↔ _
  rw [FiniteComponentIdempotents.idempotent_not_mem]
  change q' p = c ↔ FiniteComponentIdempotents.idempotent q hq (e c) ∉
    (GeometricComponentField.primeMap (k := k) (K := K) p).asIdeal
  rw [FiniteComponentIdempotents.idempotent_not_mem, ← h p]
  exact e.injective.eq_iff.symm


variable [Fintype C] [Fintype C']

/-- True scalar recovery of the whole finite function algebra, with reindexing. -/
def recovery : K ⊗[k] (C → k) ≃ₐ[K] (C' → K) := by
  classical
  exact (Algebra.TensorProduct.piScalarRight k K K C).trans (reindex (K := K) e)

omit [TopologicalSpace C] [DiscreteTopology C] [TopologicalSpace C'] [DiscreteTopology C'] [Fintype C'] in
theorem recovery_tmul (a : K) (f : C → k) (c : C') :
    recovery (k := k) e (a ⊗ₜ[k] f) c = a * algebraMap k K (f (e c)) := by
  change f (e c) • a = _
  rw [Algebra.smul_def, mul_comm]

/-- Entire tensor coordinate square, obtained from real idempotents and full finite sums. -/
theorem coordinate_square
    (h : ∀ p, e (q' p) = q (GeometricComponentField.primeMap (k := k) (K := K) p))
    (z : K ⊗[k] (C → k)) :
    FiniteComponentIdempotents.splitAlgebraMap q' hq' (recovery (k := k) (K := K) e z) =
      Algebra.TensorProduct.map (AlgHom.id k K)
        (FiniteComponentIdempotents.splitAlgebraMap q hq) z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    rw [FiniteComponentIdempotents.splitAlgebraMap_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      FiniteComponentIdempotents.splitAlgebraMap_apply]
    simp_rw [recovery_tmul, idempotent_eq q hq q' hq' e h]
    rw [TensorProduct.tmul_sum]
    have hs := e.sum_comp (fun c => a ⊗ₜ[k]
      (algebraMap k R (f c) * FiniteComponentIdempotents.idempotent q hq c))
    rw [← hs]
    apply Finset.sum_congr rfl
    intro c hc
    change ((a * algebraMap k K (f (e c))) ⊗ₜ[k] (1 : R)) *
      ((1 : K) ⊗ₜ[k] FiniteComponentIdempotents.idempotent q hq (e c)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [mul_one, one_mul]
    rw [mul_comm a]
    simpa only [Algebra.smul_def] using
      (TensorProduct.smul_tmul (f (e c)) a
        (FiniteComponentIdempotents.idempotent q hq (e c)))

/-- Literal left scalar extension is a genuine K-algebra map on entire coordinates. -/
def scalarMap {B : Type u} [CommRing B] [Algebra k B] (φ : B →ₐ[k] R) :
    K ⊗[k] B →ₐ[K] K ⊗[k] R where
  __ := (Algebra.TensorProduct.map (AlgHom.id k K) φ).toRingHom
  commutes' a := by
    change a ⊗ₜ[k] φ 1 = a ⊗ₜ[k] (1 : R)
    rw [map_one]

/-- Whole K-algebra square uses the scalar map. -/
theorem coordinate_square_hom
    (h : ∀ p, e (q' p) = q (GeometricComponentField.primeMap (k := k) (K := K) p)) :
    (FiniteComponentIdempotents.splitAlgebraMap q' hq').comp
      (recovery (k := k) (K := K) e).toAlgHom =
      scalarMap (K := K) (FiniteComponentIdempotents.splitAlgebraMap q hq) := by
  apply AlgHom.ext
  exact coordinate_square q hq q' hq' e h

end LocalDensityMass.ComponentSplitField

namespace LocalDensityMass.GeometricSplitComparison
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
  [Finite (ConnectedComponents (PrimeSpectrum R))]

/-- The finite component comparison of the prime space. -/
def comparison : (ConnectedComponents (PrimeSpectrum R) → K) →ₐ[K] R := by
  letI := Fintype.ofFinite (ConnectedComponents (PrimeSpectrum R))
  letI := connectedComponents_discrete (PrimeSpectrum R)
  exact FiniteComponentIdempotents.splitAlgebraMap
    (K := K) ConnectedComponents.mk ConnectedComponents.continuous_coe

/-- Full class coverage derives injection. No source computation needed. -/
theorem comparison_injective : Function.Injective (comparison (K := K) (R := R)) := by
  letI := Fintype.ofFinite (ConnectedComponents (PrimeSpectrum R))
  letI := connectedComponents_discrete (PrimeSpectrum R)
  exact FiniteComponentIdempotents.splitAlgebraMap_injective
    (k := K) (R := R) (C := ConnectedComponents (PrimeSpectrum R))
    ConnectedComponents.mk ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe

/-- Every finite-etale target over a closed field factors through its comparison. -/
theorem finiteEtale_existsUnique [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T]
    [Module.Finite K T] [Algebra.Etale K T] (φ : T →ₐ[K] R) :
    ∃! ψ : T →ₐ[K] (ConnectedComponents (PrimeSpectrum R) → K),
      (comparison (K := K) (R := R)).comp ψ = φ := by
  have he : SplitComponentUniversal.comparison (K := K) (Homeomorph.refl (PrimeSpectrum R)) =
      comparison (K := K) (R := R) := rfl
  rw [← he]
  exact SplitComponentUniversal.finiteEtale_existsUnique_factor (Homeomorph.refl (PrimeSpectrum R)) φ

end LocalDensityMass.GeometricSplitComparison

namespace LocalDensityMass.ComponentSplitSpec
universe u
variable {k B S R : Type u} [CommRing k] [CommRing B] [CommRing S] [CommRing R]
  [Algebra k B] [Algebra k S] [Algebra k R]

/-- Entire algebra equations reflect to Spec composition. -/
theorem square (f : S →ₐ[k] R) (g : B →ₐ[k] S) (h : B →ₐ[k] R) (he : f.comp g = h) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom h.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : B →ₐ[k] R => Spec.map (CommRingCat.ofHom a.toRingHom)) he

end LocalDensityMass.ComponentSplitSpec
