import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SpecialIdentityLocalization

/-! A finite kernel vanishing at the counit special localization has a
single unit-counit annihilator. Its principal-open comparison is an
algebra equivalence, hence transports smoothness. -/
noncomputable section
namespace LocalDensityMass.FiniteKernelNeighborhood
open SpecialIdentity
universe u
variable {A R S : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]
variable (ε : R →ₐ[A] A)

/-- A unit counit value constructs the entire point on its principal open. -/
def awayCounit (t : R) (ht : IsUnit (ε t)) : Localization.Away t →ₐ[A] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers t) (f := ε) (by
    rintro ⟨_, n, rfl⟩
    simpa only [map_pow] using ht.pow n)

omit [IsLocalRing A] in
@[simp] theorem awayCounit_coefficient (t : R) (ht : IsUnit (ε t)) (x : R) :
    awayCounit ε t ht (algebraMap R (Localization.Away t) x) = ε x :=
  IsLocalization.lift_eq _ _

/-- Finite generation combines localization annihilators into ONE unit-counit element. -/
theorem exists_annihilator (I : Ideal R) (hI : I.FG)
    (hz : ∀ x ∈ I, algebraMap R (PointRing ε) x = 0) :
    ∃ t : R, IsUnit (ε t) ∧ ∀ x ∈ I, t * x = 0 := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hI
  letI : Fintype s := hs.fintype
  have he (i : s) : ∃ d : (pointIdeal ε).primeCompl, (d : R) * (i : R) = 0 := by
    apply (IsLocalization.map_eq_zero_iff (pointIdeal ε).primeCompl (PointRing ε) (i : R)).mp
    apply hz
    rw [← hspan]
    exact Submodule.subset_span i.property
  let d (i : s) : (pointIdeal ε).primeCompl := Classical.choose (he i)
  have hd (i : s) : (d i : R) * (i : R) = 0 := Classical.choose_spec (he i)
  let t : R := ∏ i : s, (d i : R)
  have ht : IsUnit (ε t) := by
    have hM : t ∈ (pointIdeal ε).primeCompl := by
      exact Submonoid.prod_mem _ (fun i _ => (d i).property)
    exact denominator_unit ε ⟨t, hM⟩
  refine ⟨t, ht, ?_⟩
  intro x hx
  rw [← hspan] at hx
  refine Submodule.span_induction (p := fun x _ => t * x = 0) ?_ ?_ ?_ ?_ hx
  · intro x hx
    have hdiv : (d ⟨x, hx⟩ : R) ∣ t := Finset.dvd_prod_of_mem (fun i : s => (d i : R)) (Finset.mem_univ (⟨x, hx⟩ : s))
    obtain ⟨b, hb⟩ := hdiv
    rw [hb, mul_right_comm, hd ⟨x, hx⟩, zero_mul]
  · exact mul_zero t
  · intro x y hx hy htx hty
    rw [mul_add, htx, hty, add_zero]
  · intro a x hx htx
    change t * (a * x) = 0
    rw [mul_left_comm, htx, mul_zero]

variable (η : S →ₐ[A] A) (f : R →ₐ[A] S) (hf : η.comp f = ε)

/-- The entire comparison kernel has a single unit-counit annihilator. -/
theorem exists_kernel_annihilator [IsNoetherianRing R]
    (hi : Function.Injective (comparison ε η f hf)) :
    ∃ t : R, IsUnit (ε t) ∧ ∀ x ∈ RingHom.ker f.toRingHom, t * x = 0 := by
  apply exists_annihilator ε (RingHom.ker f.toRingHom) (IsNoetherian.noetherian _)
  intro x hx
  apply hi
  rw [comparison_algebraMap, map_zero]
  change algebraMap S (PointRing η) (f x) = 0
  have hfx : f x = 0 := RingHom.mem_ker.mp hx
  rw [hfx, map_zero]

/-- The principal-open map between the rings. -/
def awayComparison (t : R) : Localization.Away t →ₐ[A] Localization.Away (f t) :=
  IsLocalization.Away.mapₐ _ _ f t

omit [IsLocalRing A] in
/-- A single entire-kernel annihilator makes the same localized comparison bijective. -/
theorem awayComparison_bijective (hf_surj : Function.Surjective f) (t : R)
    (ht : ∀ x ∈ RingHom.ker f.toRingHom, t * x = 0) :
    Function.Bijective (awayComparison f t) := by
  constructor
  · change Function.Injective (IsLocalization.Away.map (Localization.Away t)
      (Localization.Away (f t)) f.toRingHom t)
    apply (IsLocalization.Away.map_injective_iff _ _ _).mpr
    intro x hx
    exact ⟨1, by simpa using ht x (RingHom.mem_ker.mpr hx)⟩
  · exact IsLocalization.Away.mapₐ_surjective_of_surjective t hf_surj

/-- The equivalence preserves the entire open map. -/
def awayEquiv (hf_surj : Function.Surjective f) (t : R)
    (ht : ∀ x ∈ RingHom.ker f.toRingHom, t * x = 0) :
    Localization.Away t ≃ₐ[A] Localization.Away (f t) :=
  AlgEquiv.ofBijective (awayComparison f t) (awayComparison_bijective f hf_surj t ht)

omit [IsLocalRing A] in
@[simp] theorem awayEquiv_coefficient (hf_surj : Function.Surjective f) (t : R)
    (ht : ∀ x ∈ RingHom.ker f.toRingHom, t * x = 0) (x : R) :
    awayEquiv f hf_surj t ht (algebraMap R (Localization.Away t) x) =
      algebraMap S (Localization.Away (f t)) (f x) := by
  change IsLocalization.Away.map _ _ f.toRingHom t (algebraMap R (Localization.Away t) x) = _
  exact IsLocalization.map_eq _ _

omit [IsLocalRing A] in
/-- Genuine ambient Smooth transports through the derived principal-open equivalence. -/
theorem away_smooth [Algebra.Smooth A R] (hf_surj : Function.Surjective f) (t : R)
    (ht : ∀ x ∈ RingHom.ker f.toRingHom, t * x = 0) :
    Algebra.Smooth A (Localization.Away (f t)) := by
  letI : Algebra.Smooth R (Localization.Away t) := inferInstance
  letI := Algebra.Smooth.comp A R (Localization.Away t)
  exact Algebra.Smooth.of_equiv (awayEquiv f hf_surj t ht)

include hf in
/-- A genuine smooth identity open is derived from finite kernel/local comparison facts. -/
theorem exists_smooth_open [IsNoetherianRing R] [Algebra.Smooth A R]
    (hf_surj : Function.Surjective f) (hi : Function.Injective (comparison ε η f hf)) :
    ∃ t : R, IsUnit (ε t) ∧ IsUnit (η (f t)) ∧
      (∀ x ∈ RingHom.ker f.toRingHom, t * x = 0) ∧
      Function.Bijective (awayComparison f t) ∧ Algebra.Smooth A (Localization.Away (f t)) := by
  obtain ⟨t, ht, hker⟩ := exists_kernel_annihilator ε η f hf hi
  have hp : η (f t) = ε t := DFunLike.congr_fun hf t
  exact ⟨t, ht, hp.symm ▸ ht, hker, awayComparison_bijective f hf_surj t hker,
    away_smooth f hf_surj t hker⟩

end LocalDensityMass.FiniteKernelNeighborhood
