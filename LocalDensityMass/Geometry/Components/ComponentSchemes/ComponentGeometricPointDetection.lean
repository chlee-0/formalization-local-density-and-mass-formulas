import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSchemeOperations

/-! Geometric field points detect maps from split finite-etale algebras.
Nilpotence is used only for differences of idempotents; reducedness of
the target algebra is never assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentGeometricPoint
universe u
variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Algebra.FiniteType K R]

/-- Every rational closed point detects nilpotence in the entire algebra. -/
theorem nilpotent_of_all_points_zero (r : R) (h : ∀ φ : R →ₐ[K] K, φ r = 0) :
    IsNilpotent r := by
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have hr : r ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro m hm
    letI : m.IsMaximal := hm.2
    let E := R ⧸ m
    letI : Field E := Ideal.Quotient.field m
    letI : Module.Finite K E := finite_of_finite_type_of_isJacobsonRing K E
    let τ : E →ₐ[K] K := IsAlgClosed.lift
    have hz := h (τ.comp (Ideal.Quotient.mkₐ K m))
    have he : (Ideal.Quotient.mkₐ K m) r = 0 := τ.injective (hz.trans (map_zero τ).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, Ideal.mem_bot.mp hn⟩

/-- Idempotents are determined by rational point values, even in a
nonreduced ring and including zero algebras. -/
theorem idempotent_eq_of_points {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : ∀ φ : R →ₐ[K] K, φ e = φ f) : e = f := by
  apply eq_of_isNilpotent_sub_of_isIdempotentElem he hf
  apply nilpotent_of_all_points_zero (K := K)
  intro φ
  rw [map_sub, h φ, sub_self]

variable {C : Type u} [Fintype C] [DecidableEq C]

/-- Entire maps from split functions agree if their geometric-point
composites agree. No reducedness or map-equality certificate is supplied. -/
theorem split_maps_ext (f g : (C → K) →ₐ[K] R)
    (h : ∀ φ : R →ₐ[K] K, φ.comp f = φ.comp g) : f = g := by
  have hi : ∀ c, f (Pi.single c 1) = g (Pi.single c 1) := by
    intro c
    have he : IsIdempotentElem (Pi.single c 1 : C → K) := by
      ext d
      simp only [Pi.mul_apply, Pi.single_apply]
      split_ifs <;> simp
    apply idempotent_eq_of_points (K := K) (he.map f) (he.map g)
    intro φ
    exact AlgHom.congr_fun (h φ) _
  apply AlgHom.ext
  intro b
  have hb : b = ∑ c, algebraMap K (C → K) (b c) * Pi.single c 1 := by
    ext c
    simp [Pi.single_apply]
  rw [hb, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [map_mul, map_mul, f.commutes, g.commutes, hi c]

end LocalDensityMass.ComponentGeometricPoint

namespace LocalDensityMass.FiniteComponentIdempotents
open TopologicalSpace
universe u
variable {K R C : Type u} [Field K] [CommRing R] [Algebra K R]
  [TopologicalSpace C] [DiscreteTopology C] [Fintype C]

/-- Every scalar field evaluation retains the component coefficient. -/
theorem splitAlgebraMap_evaluation (q : PrimeSpectrum R → C) (hq : Continuous q)
    (φ : R →ₐ[K] K) (f : C → K) :
    φ (splitAlgebraMap q hq f) =
      f (q (PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩)) := by
  let p : PrimeSpectrum R := PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩
  let a := f (q p)
  have hm : splitAlgebraMap q hq (f - algebraMap K (C → K) a) ∈ p.asIdeal := by
    rw [splitAlgebraMap_mem_prime]
    change f (q p) - a = 0
    exact sub_self _
  change φ (splitAlgebraMap q hq (f - algebraMap K (C → K) a)) = 0 at hm
  have hh : φ (splitAlgebraMap q hq f) - a = 0 := by
    simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hm
  exact sub_eq_zero.mp hh

end LocalDensityMass.FiniteComponentIdempotents

namespace LocalDensityMass.ComponentGeometricPoint
universe u
variable {k K B R C : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [Fintype C] [DecidableEq C]

/-- Scalar recovery reflects all geometric point composites to an entire
base-field algebra equation. The receiving ring need not be reduced. -/
theorem descended_maps_ext (e : K ⊗[k] B ≃ₐ[K] (C → K))
    (f g : B →ₐ[k] R) (h : ∀ φ : R →ₐ[k] K, φ.comp f = φ.comp g) : f = g := by
  let fK : K ⊗[k] B →ₐ[K] K ⊗[k] R :=
    Algebra.TensorProduct.map (AlgHom.id K K) f
  let gK : K ⊗[k] B →ₐ[K] K ⊗[k] R :=
    Algebra.TensorProduct.map (AlgHom.id K K) g
  have hK : fK.comp e.symm.toAlgHom = gK.comp e.symm.toAlgHom := by
    apply split_maps_ext
    intro Φ
    let φ : R →ₐ[k] K := (Φ.restrictScalars k).comp Algebra.TensorProduct.includeRight
    have hh : Φ.comp fK = Φ.comp gK := by
      apply AlgHom.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [AlgHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
      | tmul a b =>
        have hb : Φ (1 ⊗ₜ[k] f b) = Φ (1 ⊗ₜ[k] g b) := AlgHom.congr_fun (h φ) b
        have ht (r : R) : a ⊗ₜ[k] r = a • (1 ⊗ₜ[k] r) := by
          rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
        change Φ (a ⊗ₜ[k] f b) = Φ (a ⊗ₜ[k] g b)
        rw [ht, ht, map_smul, map_smul, hb]
    exact congrArg (fun t => t.comp e.symm.toAlgHom) hh
  apply AlgHom.ext
  intro b
  apply TensorFixedScalar.includeRight_injective (k := k) (K := K)
  change (1 : K) ⊗ₜ[k] f b = (1 : K) ⊗ₜ[k] g b
  have hh := AlgHom.congr_fun hK (e (1 ⊗ₜ[k] b))
  change fK (e.symm (e (1 ⊗ₜ[k] b))) = gK (e.symm (e (1 ⊗ₜ[k] b))) at hh
  rw [e.symm_apply_apply] at hh
  simpa only [fK, gK, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using hh

end LocalDensityMass.ComponentGeometricPoint
