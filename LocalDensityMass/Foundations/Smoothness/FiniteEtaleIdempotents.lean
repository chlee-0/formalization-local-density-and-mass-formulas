import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.Foundations.FlatDescent.FlatClosure
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Smooth.Flat

/-! Adic completeness and idempotent lifts for finite étale algebras.
No local decomposition, factorization-lifting or smoothening certificate. -/
noncomputable section
namespace LocalDensityMass.FiniteEtaleIdempotents
open Polynomial Module

section Module
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- Ideal multiples of a free module are exactly the vectors with ideal-valued coordinates. -/
theorem basis_mem_ideal_smul_top (b : Basis ι R M) (I : Ideal R) (x : M) :
    x ∈ I • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr m hm
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using I.mul_mem_right _ hr
    · intro x y ihx ihy
      simpa only [map_add, Finsupp.add_apply] using I.add_mem ihx ihy
  · intro hx
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem_smul (hx i) (Submodule.mem_top))

/-- Coordinatewise completeness gives completeness of every finite free module. -/
theorem adicComplete_of_basis (b : Basis ι R M) (I : Ideal R)
    [IsAdicComplete I R] : IsAdicComplete I M := by
  classical
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply b.repr.injective
    ext i
    simp only [map_zero, Finsupp.zero_apply]
    apply IsHausdorff.haus (inferInstance : IsHausdorff I R)
    intro n
    have h := (basis_mem_ideal_smul_top b (I ^ n) x).mp (by simpa [SModEq.sub_mem] using hx n) i
    simpa [SModEq.sub_mem] using h
  · intro f hf
    have hc (i : ι) : ∃ L : R, ∀ n, b.repr (f n) i ≡ L
        [SMOD (I ^ n • (⊤ : Submodule R R))] := by
      apply IsPrecomplete.prec (inferInstance : IsPrecomplete I R)
      intro m n hmn
      have h := (basis_mem_ideal_smul_top b (I ^ m) (f m - f n)).mp
        (by simpa [SModEq.sub_mem] using hf hmn) i
      simpa [SModEq.sub_mem, map_sub, Finsupp.sub_apply] using h
    choose L hL using hc
    let l : ι →₀ R := Finsupp.equivFunOnFinite.symm L
    refine ⟨b.repr.symm l, ?_⟩
    intro n
    rw [SModEq.sub_mem, basis_mem_ideal_smul_top b]
    intro i
    simp only [map_sub, Finsupp.sub_apply]
    change b.repr (f n) i - b.repr (b.repr.symm l) i ∈ I ^ n
    rw [LinearEquiv.apply_symm_apply]
    change b.repr (f n) i - L i ∈ (I ^ n : Submodule R R)
    simpa [SModEq.sub_mem] using hL i n
end Module

section CompleteRing
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The mapped ideal and the base-module filtration are the same filtration. -/
theorem adicComplete_map (I : Ideal R) [IsAdicComplete I S] :
    IsAdicComplete (I.map (algebraMap R S)) S := by
  refine { haus' := ?_, prec' := ?_ }
  · exact (IsHausdorff.map_algebraMap_iff (I := I)).mpr inferInstance |>.haus'
  · intro f hf
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I S)
      (f := f) (by
        intro m n hmn
        rw [SModEq.sub_mem]
        simp only [Ideal.smul_top_eq_map, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
        change f m - f n ∈ Ideal.map (algebraMap R S) (I ^ m)
        simpa only [SModEq.sub_mem, Ideal.smul_top_eq_map, smul_eq_mul, Ideal.mul_top,
          ← Ideal.map_pow] using hf hmn)
    exact ⟨L, by
      intro n
      have h := hL n
      simp only [SModEq.sub_mem, Ideal.smul_top_eq_map, smul_eq_mul, Ideal.mul_top,
        ← Ideal.map_pow] at h
      change f n - L ∈ Ideal.map (algebraMap R S) (I ^ n) at h
      simpa only [SModEq.sub_mem, Ideal.smul_top_eq_map, smul_eq_mul, Ideal.mul_top,
        ← Ideal.map_pow] using h⟩

end CompleteRing


section Idempotents
variable {R : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]

/-- An idempotent in the Henselian ideal is zero, by regular cancellation of 1-e. -/
theorem idempotent_eq_zero_of_mem {e : R} (he : IsIdempotentElem e) (heI : e ∈ I) :
    e = 0 := by
  have hu : IsUnit (1 - e) := Ideal.isUnit_of_sub_one_mem_jacobson _ (by
    simpa using (HenselianRing.jac (R := R) (I := I)) (I.neg_mem heI))
  apply hu.mul_left_cancel
  simp [sub_mul, he.eq]

/-- Two idempotents with the same residue must agree. -/
theorem idempotent_eq_of_sub_mem {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e - f ∈ I) : e = f := by
  have h₁ : e * (1 - f) = 0 := idempotent_eq_zero_of_mem I (he.mul hf.one_sub) (by
    have h := I.mul_mem_right (1 - f) hef
    convert h using 1; simp [sub_mul, mul_sub, hf.eq])
  have h₂ : f * (1 - e) = 0 := idempotent_eq_zero_of_mem I (hf.mul he.one_sub) (by
    have h := I.mul_mem_right (1 - e) (I.neg_mem hef)
    convert h using 1; simp [neg_sub, sub_mul, mul_sub, he.eq])
  calc
    e = e * f := (sub_eq_zero.mp (by simpa [mul_sub] using h₁))
    _ = f * e := mul_comm _ _
    _ = f := (sub_eq_zero.mp (by simpa [mul_sub] using h₂)).symm

/-- Simple-root lifting for X²-X gives the unique lift of a quotient idempotent. -/
theorem existsUnique_idempotent_lift (e₀ : R ⧸ I) (he₀ : IsIdempotentElem e₀) :
    ∃! e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = e₀ := by
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective e₀
  let p : R[X] := X ^ 2 - X
  have hp : p.Monic := by dsimp [p]; monicity; norm_num
  have hv : p.eval a₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [p, pow_two] using sub_eq_zero.mpr he₀.eq
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval a₀)) := by
    have hs : (2 * Ideal.Quotient.mk I a₀ - 1) * (2 * Ideal.Quotient.mk I a₀ - 1) = 1 := by
      calc
        _ = 4 * (Ideal.Quotient.mk I a₀ * Ideal.Quotient.mk I a₀ - Ideal.Quotient.mk I a₀) + 1 := by ring
        _ = 1 := by rw [he₀.eq]; ring
    have hu : IsUnit (2 * Ideal.Quotient.mk I a₀ - 1) := ⟨⟨_, _, hs, hs⟩, rfl⟩
    simpa [p, derivative_pow, map_ofNat] using hu
  obtain ⟨e, he, hm⟩ := HenselianRing.is_henselian p hp a₀ hv hd
  have hie : IsIdempotentElem e := by
    exact sub_eq_zero.mp (by simpa [p, IsRoot, pow_two] using he)
  have hme : Ideal.Quotient.mk I e = Ideal.Quotient.mk I a₀ := Ideal.Quotient.eq.mpr hm
  refine ⟨e, ⟨hie, hme⟩, ?_⟩
  intro y hy
  exact idempotent_eq_of_sub_mem I hy.1 hie
    (Ideal.Quotient.eq.mp (hy.2.trans hme.symm))

/-- The quotient map gives an equivalence between idempotent carriers. -/
def idempotentsEquiv : {e : R // IsIdempotentElem e} ≃
    {e : R ⧸ I // IsIdempotentElem e} :=
  Equiv.ofBijective (fun e => ⟨Ideal.Quotient.mk I e, e.2.map _⟩) (by
    constructor
    · intro e f h
      apply Subtype.ext
      exact idempotent_eq_of_sub_mem I e.2 f.2 (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
    · intro e₀
      obtain ⟨e, he, hu⟩ := existsUnique_idempotent_lift I e₀ e₀.2
      exact ⟨⟨e, he.1⟩, Subtype.ext he.2⟩)

@[simp] theorem idempotentsEquiv_apply (e : {e : R // IsIdempotentElem e}) :
    (idempotentsEquiv I e).val = Ideal.Quotient.mk I e := rfl

/-- The lift chosen through the proved equivalence, with no lift certificate. -/
def liftIdempotent (e₀ : R ⧸ I) (he₀ : IsIdempotentElem e₀) : R :=
  (idempotentsEquiv I).symm ⟨e₀, he₀⟩

theorem liftIdempotent_idem (e₀ : R ⧸ I) (he₀ : IsIdempotentElem e₀) :
    IsIdempotentElem (liftIdempotent I e₀ he₀) :=
  ((idempotentsEquiv I).symm ⟨e₀, he₀⟩).property

@[simp] theorem liftIdempotent_reduce (e₀ : R ⧸ I) (he₀ : IsIdempotentElem e₀) :
    Ideal.Quotient.mk I (liftIdempotent I e₀ he₀) = e₀ := by
  exact congrArg Subtype.val ((idempotentsEquiv I).apply_symm_apply ⟨e₀, he₀⟩)

omit [HenselianRing R I] in
/-- Every field reduction sends an idempotent to zero or one. -/
theorem field_map_idempotent {K : Type*} [Field K] (φ : R →+* K)
    {e : R} (he : IsIdempotentElem e) : φ e = 0 ∨ φ e = 1 := by
  have h : φ e * (φ e - 1) = 0 := by
    rw [mul_sub, ← map_mul, he.eq, mul_one, sub_self]
  exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

/-- Complete orthogonal families lift through the same quotient map. -/
theorem lift_completeOrthogonal {ι : Type*} [Fintype ι]
    (e₀ : ι → R ⧸ I) (he₀ : CompleteOrthogonalIdempotents e₀) :
    CompleteOrthogonalIdempotents (fun i => liftIdempotent I (e₀ i) (he₀.idem i)) := by
  classical
  let e (i : ι) := liftIdempotent I (e₀ i) (he₀.idem i)
  have hi (i : ι) : IsIdempotentElem (e i) := liftIdempotent_idem I _ _
  have ho : Pairwise (fun i j => e i * e j = 0) := by
    intro i j hij
    apply idempotent_eq_zero_of_mem I ((hi i).mul (hi j))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    simpa [e] using he₀.ortho hij
  have hs : IsIdempotentElem (∑ i, e i) := (show OrthogonalIdempotents e from ⟨hi, ho⟩).isIdempotentElem_sum
  refine ⟨⟨hi, ho⟩, ?_⟩
  apply idempotent_eq_of_sub_mem I hs IsIdempotentElem.one
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, map_one]
  simpa [e] using sub_eq_zero.mpr he₀.complete


omit [HenselianRing R I] in
/-- A field evaluation selects exactly one component of a complete orthogonal family. -/
theorem field_map_completeOrthogonal {ι K : Type*} [Fintype ι] [Field K]
    (φ : R →+* K) (e : ι → R) (he : CompleteOrthogonalIdempotents e) :
    ∃! i : ι, φ (e i) = 1 := by
  classical
  have hs : ∑ i, φ (e i) = 1 := by rw [← map_sum, he.complete, map_one]
  have hex : ∃ i, φ (e i) = 1 := by
    by_contra! hn
    have hz : ∀ i, φ (e i) = 0 := fun i =>
      (field_map_idempotent φ (he.idem i)).resolve_right (hn i)
    simp [hz] at hs
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have h := congrArg φ (he.ortho hji)
  simp [map_mul, map_zero, hi, hj] at h

omit [HenselianRing R I] in
/-- The selected field reduction factors through the literal idempotent component quotient. -/
def componentReduction {K : Type*} [Field K] (φ : R →+* K) (e : R)
    (he : φ e = 1) : (R ⧸ Ideal.span {1 - e}) →+* K :=
  Ideal.Quotient.lift _ φ (by
    have hle : Ideal.span {1 - e} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker, map_sub, map_one, he]
    intro a ha
    exact hle ha)

omit [HenselianRing R I] in
@[simp] theorem componentReduction_apply {K : Type*} [Field K] (φ : R →+* K)
    (e : R) (he : φ e = 1) (x : R) :
    componentReduction φ e he (Ideal.Quotient.mk _ x) = φ x := rfl


omit [HenselianRing R I] in
/-- The selected component preserves the given base algebra, not just ring operations. -/
def componentReductionAlgHom {A K : Type*} [CommRing A] [Field K]
    [Algebra A R] [Algebra A K] (φ : R →ₐ[A] K) (e : R) (he : φ e = 1) :
    (R ⧸ Ideal.span {1 - e}) →ₐ[A] K :=
  Ideal.Quotient.liftₐ _ φ (by
    have hle : Ideal.span {1 - e} ≤ RingHom.ker φ.toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker, map_sub, map_one, he]
    intro a ha
    exact hle ha)

omit [HenselianRing R I] in
@[simp] theorem componentReductionAlgHom_apply {A K : Type*} [CommRing A] [Field K]
    [Algebra A R] [Algebra A K] (φ : R →ₐ[A] K) (e : R) (he : φ e = 1) (x : R) :
    componentReductionAlgHom φ e he (Ideal.Quotient.mk _ x) = φ x := rfl

end Idempotents

section Etale
variable {A O : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Finite étale algebras over a complete DVR are complete for the mapped maximal ideal. -/
theorem etaleAdicComplete :
    IsAdicComplete ((IsLocalRing.maximalIdeal A).map (algebraMap A O)) O := by
  letI : Module.IsTorsionFree A O := FlatClosure.torsionFree_of_flat A
  letI : Module.Free A O := inferInstance
  letI := adicComplete_of_basis (Module.Free.chooseBasis A O) (IsLocalRing.maximalIdeal A)
  exact adicComplete_map _

/-- The Henselian property of the finite algebra is derived, without locality. -/
theorem etaleHenselian :
    HenselianRing O ((IsLocalRing.maximalIdeal A).map (algebraMap A O)) := by
  letI := etaleAdicComplete (A := A) (O := O)
  infer_instance

/-- Every special-fiber idempotent lifts uniquely in the finite étale algebra. -/
theorem etale_existsUnique_idempotent_lift
    (e₀ : O ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A O))
    (he₀ : IsIdempotentElem e₀) :
    ∃! e : O, IsIdempotentElem e ∧ Ideal.Quotient.mk _ e = e₀ := by
  letI := etaleHenselian (A := A) (O := O)
  exact existsUnique_idempotent_lift _ e₀ he₀

omit [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The two complementary quotients are finite étale, as idempotent localizations. -/
theorem quotient_finiteEtale {e : O} (he : IsIdempotentElem e) :
    Module.Finite A (O ⧸ Ideal.span {1 - e}) ∧
      Algebra.Etale A (O ⧸ Ideal.span {1 - e}) := by
  letI : IsLocalization.Away e (O ⧸ Ideal.span {1 - e}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem he
  letI : Algebra.Etale O (O ⧸ Ideal.span {1 - e}) :=
    Algebra.Etale.of_isLocalizationAway e
  exact ⟨inferInstance, Algebra.Etale.comp A O _⟩

/-- The literal finite algebra splits using the derived lift of a special-fiber idempotent. -/
def specialFiberSplit
    (e₀ : O ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A O))
    (he₀ : IsIdempotentElem e₀) :
    letI := etaleHenselian (A := A) (O := O)
    let e := liftIdempotent ((IsLocalRing.maximalIdeal A).map (algebraMap A O)) e₀ he₀
    O ≃ₐ[A] (O ⧸ Ideal.span {1 - e}) × (O ⧸ Ideal.span {e}) := by
  letI := etaleHenselian (A := A) (O := O)
  let e := liftIdempotent ((IsLocalRing.maximalIdeal A).map (algebraMap A O)) e₀ he₀
  have he : IsIdempotentElem e := liftIdempotent_idem _ _ _
  exact AlgEquiv.prodQuotientOfIsIdempotentElem A he.one_sub he
    (by ring) (by rw [sub_mul, one_mul, he.eq, sub_self])

/-- A complete special-fiber family gives a literal product of finite étale quotients. -/
def specialFiberPiSplit {ι : Type*} [Fintype ι]
    (e₀ : ι → O ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A O))
    (he₀ : CompleteOrthogonalIdempotents e₀) :
    letI := etaleHenselian (A := A) (O := O)
    let e := fun i => liftIdempotent ((IsLocalRing.maximalIdeal A).map (algebraMap A O))
      (e₀ i) (he₀.idem i)
    O ≃ₐ[A] ∀ i, O ⧸ Ideal.span {1 - e i} := by
  letI := etaleHenselian (A := A) (O := O)
  let e := fun i => liftIdempotent ((IsLocalRing.maximalIdeal A).map (algebraMap A O))
    (e₀ i) (he₀.idem i)
  exact AlgEquiv.ofBijective (Pi.algHom A _ (fun i => Ideal.Quotient.mkₐ A (Ideal.span {1 - e i})))
    (lift_completeOrthogonal _ e₀ he₀).bijective_pi

@[simp] theorem specialFiberPiSplit_apply {ι : Type*} [Fintype ι]
    (e₀ : ι → O ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A O))
    (he₀ : CompleteOrthogonalIdempotents e₀) (x : O) (i : ι) :
    letI := etaleHenselian (A := A) (O := O)
    specialFiberPiSplit e₀ he₀ x i = Ideal.Quotient.mk _ x := rfl

end Etale

section Source
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
variable {O : Type*} [CommRing O] [Algebra (FiniteExtension.Integers F) O]
variable [Module.Finite (FiniteExtension.Integers F) O] [Algebra.Etale (FiniteExtension.Integers F) O]

/-- No source completeness, basis, local-factor or target-locality certificate is supplied. -/
theorem etaleAdicComplete_integers :
    IsAdicComplete ((IsLocalRing.maximalIdeal (FiniteExtension.Integers F)).map
      (algebraMap (FiniteExtension.Integers F) O)) O := by
  letI : IsDiscreteValuationRing (FiniteExtension.Integers F) :=
    (FiniteExtension.integer_facts F).2.1
  letI := FiniteExtension.integer_isAdicComplete F
  exact etaleAdicComplete

/-- Special-fiber idempotents of all finite étale algebras lift uniquely. -/
theorem existsUnique_idempotent_lift_integers
    (e₀ : O ⧸ (IsLocalRing.maximalIdeal (FiniteExtension.Integers F)).map
      (algebraMap (FiniteExtension.Integers F) O))
    (he₀ : IsIdempotentElem e₀) : ∃! e : O, IsIdempotentElem e ∧ Ideal.Quotient.mk _ e = e₀ := by
  letI := etaleAdicComplete_integers F (O := O)
  exact existsUnique_idempotent_lift _ _ he₀

/-- Finite étale algebras split over a complete special-fiber family. -/
def latticeSpecialFiberPiSplit {ι : Type*} [Fintype ι]
    (e₀ : ι → O ⧸ (IsLocalRing.maximalIdeal (FiniteExtension.Integers F)).map
      (algebraMap (FiniteExtension.Integers F) O))
    (he₀ : CompleteOrthogonalIdempotents e₀) :
    letI := etaleAdicComplete_integers F (O := O)
    let e := fun i => liftIdempotent
      ((IsLocalRing.maximalIdeal (FiniteExtension.Integers F)).map
        (algebraMap (FiniteExtension.Integers F) O)) (e₀ i) (he₀.idem i)
    O ≃ₐ[FiniteExtension.Integers F] ∀ i, O ⧸ Ideal.span {1 - e i} := by
  letI : IsDiscreteValuationRing (FiniteExtension.Integers F) :=
    (FiniteExtension.integer_facts F).2.1
  letI := FiniteExtension.integer_isAdicComplete F
  exact specialFiberPiSplit e₀ he₀

end Source
end LocalDensityMass.FiniteEtaleIdempotents
