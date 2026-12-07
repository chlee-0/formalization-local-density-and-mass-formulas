import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Smoothness everywhere from one point (background for Milne 17.61(a))

* `formallySmooth_of_forall_isSmoothAt_maximal`: a finitely presented `A`-algebra `B` with `B`
  Jacobson is formally smooth if it is smooth at every maximal ideal (the smooth locus is open).
* `isSmoothAt_iff_of_ringEquiv`: ring automorphisms `τ` of `A` and `σ` of `B` with
  `σ ∘ f = f ∘ τ` carry the smooth locus to itself.
* `exists_algHom_ker_eq_of_isMaximal`: over an algebraically closed field `K`, every maximal ideal
  of a finite type `K`-algebra is the kernel of a `K`-point (Nullstellensatz).
* `formallySmooth_of_isSmoothAt_of_translations`, `flat_of_isSmoothAt_of_translations`: if `B` is
  smooth over `A` at the kernel of one `K`-point and compatible automorphism pairs move that point
  to every `K`-point, then `B` is formally smooth, hence (finitely presented) smooth and flat.
-/

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section SmoothLocus

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **Smooth at all maximal ideals implies formally smooth** (finitely presented, Jacobson
target). -/
theorem formallySmooth_of_forall_isSmoothAt_maximal [Algebra.FinitePresentation A B]
    [IsJacobsonRing B] (h : ∀ (m : Ideal B) [m.IsMaximal], Algebra.IsSmoothAt A m) :
    Algebra.FormallySmooth A B := by
  rw [← Algebra.smoothLocus_eq_univ_iff]
  by_contra hne
  have hZ : ((Algebra.smoothLocus A B)ᶜ).Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨x, hxZ, hx⟩ := nonempty_inter_closedPoints hZ
    Algebra.isOpen_smoothLocus.isClosed_compl.isLocallyClosed
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  exact hxZ (h x.asIdeal)

/-- **Transport of the smooth locus.** If `σ ∘ f = f ∘ τ` for ring automorphisms `τ` of `A` and
`σ` of `B`, then `B` is smooth over `A` at `q` iff it is smooth at `σ⁻¹(q)`. -/
theorem isSmoothAt_iff_of_ringEquiv (τ : A ≃+* A) (σ : B ≃+* B)
    (hcomm : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) (q q' : Ideal B) [q.IsPrime]
    [q'.IsPrime] (hq : q' = q.comap (σ : B →+* B)) :
    Algebra.IsSmoothAt A q' ↔ Algebra.IsSmoothAt A q := by
  subst hq
  have H : (q.comap (σ : B →+* B)).primeCompl.map σ.toMonoidHom = q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨σ.symm x, ?_, by simp⟩
      change σ.symm x ∉ q.comap (σ : B →+* B)
      rw [Ideal.mem_comap]
      simpa using hx
  let e : Localization.AtPrime (q.comap (σ : B →+* B)) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (M := (q.comap (σ : B →+* B)).primeCompl)
      (T := q.primeCompl) _ _ σ H
  have hkey : (e : Localization.AtPrime (q.comap (σ : B →+* B)) →+* Localization.AtPrime q).comp
      (algebraMap A (Localization.AtPrime (q.comap (σ : B →+* B)))) =
      (algebraMap A (Localization.AtPrime q)).comp (τ : A →+* A) := by
    ext a
    simp only [RingHom.comp_apply, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime (q.comap (σ : B →+* B))),
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime q)]
    rw [IsLocalization.ringEquivOfRingEquiv_eq, hcomm]
  have he : (e : Localization.AtPrime (q.comap (σ : B →+* B)) →+*
      Localization.AtPrime q).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (by exact e.bijective)
  have he' : (e.symm : Localization.AtPrime q →+*
      Localization.AtPrime (q.comap (σ : B →+* B))).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (by exact e.symm.bijective)
  rw [Algebra.IsSmoothAt, Algebra.IsSmoothAt, ← RingHom.formallySmooth_algebraMap,
    ← RingHom.formallySmooth_algebraMap]
  constructor
  · intro h
    have h1 : ((algebraMap A (Localization.AtPrime q)).comp (τ : A →+* A)).FormallySmooth := by
      rw [← hkey]
      exact RingHom.FormallySmooth.comp h he
    have h2 := RingHom.FormallySmooth.comp
      (RingHom.FormallySmooth.of_bijective (f := (τ.symm : A →+* A)) τ.symm.bijective) h1
    have heq : ((algebraMap A (Localization.AtPrime q)).comp (τ : A →+* A)).comp
        (τ.symm : A →+* A) = algebraMap A (Localization.AtPrime q) := by
      ext a
      simp
    rwa [heq] at h2
  · intro h
    have h1 : ((algebraMap A (Localization.AtPrime q)).comp (τ : A →+* A)).FormallySmooth :=
      RingHom.FormallySmooth.comp
        (RingHom.FormallySmooth.of_bijective (f := (τ : A →+* A)) τ.bijective) h
    rw [← hkey] at h1
    have h2 := RingHom.FormallySmooth.comp h1 he'
    have heq : (e.symm : Localization.AtPrime q →+* _).comp
        ((e : _ →+* Localization.AtPrime q).comp
          (algebraMap A (Localization.AtPrime (q.comap (σ : B →+* B))))) =
        algebraMap A (Localization.AtPrime (q.comap (σ : B →+* B))) := by
      ext a
      simp
    rwa [heq] at h2

end SmoothLocus

section Nullstellensatz

/-- **Nullstellensatz.** Over an algebraically closed field, every maximal ideal of a finite type
algebra is the kernel of a point. -/
theorem exists_algHom_ker_eq_of_isMaximal {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (m : Ideal B) [m.IsMaximal] :
    ∃ e : B →ₐ[K] K, RingHom.ker e = m := by
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  have hsurj : Function.Surjective (algebraMap K (B ⧸ m)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ m)).2
  let φ : K ≃ₐ[K] B ⧸ m :=
    AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ m)) ⟨(algebraMap K (B ⧸ m)).injective, hsurj⟩
  refine ⟨φ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m), ?_⟩
  ext x
  rw [RingHom.mem_ker]
  change φ.symm (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
  rw [map_eq_zero_iff _ φ.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end Nullstellensatz

section Translations

attribute [local instance] RingHom.ker_isPrime

variable {K A B : Type*} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B] [Algebra K B]
  [Algebra A B] [Algebra.FiniteType K B] [Algebra.FinitePresentation A B]

/-- **Smooth at one point and transitive translations imply formally smooth.** -/
theorem formallySmooth_of_isSmoothAt_of_translations (e₀ : B →ₐ[K] K)
    (h₀ : Algebra.IsSmoothAt A (RingHom.ker e₀))
    (htrans : ∀ e : B →ₐ[K] K, ∃ (τ : A ≃+* A) (σ : B ≃+* B),
      (∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) ∧ ∀ b, e (σ b) = e₀ b) :
    Algebra.FormallySmooth A B := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  refine formallySmooth_of_forall_isSmoothAt_maximal fun m _ ↦ ?_
  obtain ⟨e, he⟩ := exists_algHom_ker_eq_of_isMaximal (K := K) m
  obtain ⟨τ, σ, hcomm, hσ⟩ := htrans e
  have hq : RingHom.ker e₀ = m.comap (σ : B →+* B) := by
    ext b
    rw [Ideal.mem_comap, ← he, RingHom.mem_ker, RingHom.mem_ker, RingHom.coe_coe, hσ]
  exact (isSmoothAt_iff_of_ringEquiv τ σ hcomm m (RingHom.ker e₀) hq).mp h₀

/-- Flatness from smoothness at one point and transitive translations. -/
theorem flat_of_isSmoothAt_of_translations (e₀ : B →ₐ[K] K)
    (h₀ : Algebra.IsSmoothAt A (RingHom.ker e₀))
    (htrans : ∀ e : B →ₐ[K] K, ∃ (τ : A ≃+* A) (σ : B ≃+* B),
      (∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) ∧ ∀ b, e (σ b) = e₀ b) :
    Module.Flat A B := by
  have : Algebra.FormallySmooth A B := formallySmooth_of_isSmoothAt_of_translations e₀ h₀ htrans
  have : Algebra.Smooth A B := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.flat A B

end Translations

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
