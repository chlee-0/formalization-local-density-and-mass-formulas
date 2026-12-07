import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MultiplicativeTypeCover
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-! The fppf splitting family of B.1.1 pulls back to a splitting family. -/

noncomputable section

open scoped TensorProduct BigOperators
open CategoryTheory

namespace LocalDensityMass.Foundations.ConradB35

universe u

private theorem prime_of_finiteProduct {ι : Type u} [Fintype ι]
    {B : ι → Type u} [∀ i, CommRing (B i)] (p : PrimeSpectrum (∀ i, B i)) :
    ∃ i, ∃ q : PrimeSpectrum (B i), PrimeSpectrum.comap (Pi.evalRingHom B i) q = p := by
  classical
  let e (i : ι) : ∀ j, B j := Pi.single i 1
  have he : ∑ i, e i = 1 := by
    funext j
    simp [e, Pi.single_apply]
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ p.asIdeal := by
    by_contra! h
    have hsum : (∑ i, e i) ∈ p.asIdeal := p.asIdeal.sum_mem fun i _ => h i
    rw [he] at hsum
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr hsum)
  have hker : RingHom.ker (Pi.evalRingHom B i) ≤ p.asIdeal := by
    intro x hx
    have hz : e i * x = 0 := by
      funext j
      by_cases hij : j = i
      · subst j
        simpa [e] using (show x i = 0 from hx)
      · simp [e, Pi.single_eq_of_ne hij]
    exact (p.isPrime.mem_or_mem (hz ▸ p.asIdeal.zero_mem)).resolve_left hi
  let q : Ideal (B i) := p.asIdeal.map (Pi.evalRingHom B i)
  have hs : Function.Surjective (Pi.evalRingHom B i) := fun b => ⟨Pi.single i b, by simp⟩
  letI hq : q.IsPrime := Ideal.map_isPrime_of_surjective hs hker
  refine ⟨i, ⟨q, hq⟩, PrimeSpectrum.ext ?_⟩
  change Ideal.comap (Pi.evalRingHom B i) (Ideal.map (Pi.evalRingHom B i) p.asIdeal) = p.asIdeal
  rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

private theorem baseChange_splitFamily_covers {A K : Type u}
    [CommRing A] [CommRing K] [Algebra A K] {ι : Type u} [Fintype ι]
    (B : ι → CommAlgCat.{u} A) [∀ i, Module.Flat A (B i)]
    (h : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i),
      PrimeSpectrum.comap (algebraMap A (B i)) q = p) (p : PrimeSpectrum K) :
    ∃ i, ∃ q : PrimeSpectrum (K ⊗[A] B i),
      PrimeSpectrum.comap (algebraMap K (K ⊗[A] B i)) q = p := by
  classical
  letI productFlat : Module.FaithfullyFlat A (∀ i, B i) :=
    faithfullyFlat_pi_of_spectrum_cover (fun i => B i) h
  obtain ⟨r, hr⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := K) (B := K ⊗[A] (∀ i, B i)) p
  let e := Algebra.TensorProduct.piRight A K K (fun i => B i)
  obtain ⟨i, q, hq⟩ := prime_of_finiteProduct (PrimeSpectrum.comap e.symm.toRingHom r)
  refine ⟨i, q, ?_⟩
  have hc : (Pi.evalRingHom (fun i => K ⊗[A] B i) i).comp (algebraMap K _) =
      algebraMap K (K ⊗[A] B i) := rfl
  rw [← hc, PrimeSpectrum.comap_comp_apply, hq, ← PrimeSpectrum.comap_comp_apply]
  have he : e.symm.toRingHom.comp (algebraMap K (∀ j, K ⊗[A] B j)) =
      algebraMap K (K ⊗[A] (∀ j, B j)) := RingHom.ext e.symm.commutes
  rw [he, hr]

theorem isMultiplicativeType_of_iso {A : Type u} [CommRing A] {G H : CommHopfAlgCat.{u} A}
    (e : G ≅ H) (h : IsMultiplicativeType H) : IsMultiplicativeType G := by
  intro p
  obtain ⟨S, hflat, hfp, hq, M, ⟨i⟩⟩ := h p
  exact ⟨S, hflat, hfp, hq, M,
    ⟨(TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e ≪≫ i⟩⟩

/-- Multiplicative type is preserved by arbitrary scalar extension. -/
theorem isMultiplicativeType_baseChange {A K : Type u} [CommRing A] [CommRing K]
    [Algebra A K] {H : CommHopfAlgCat.{u} A} (hH : IsMultiplicativeType H) :
    IsMultiplicativeType (TauCeti.CommHopfAlgCat.baseChange (K := K) H) := by
  classical
  choose B hB using hH
  let U (p : PrimeSpectrum A) := Set.range (PrimeSpectrum.comap (algebraMap A (B p)))
  have hopen (p : PrimeSpectrum A) : IsOpen (U p) := by
    letI : Module.Flat A (B p) := (hB p).1
    letI : Algebra.FinitePresentation A (B p) := (hB p).2.1
    have h := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := A) (S := B p)
    simpa only [Set.image_univ] using h (Set.univ : Set (PrimeSpectrum (B p))) isOpen_univ
  have hcover : (Set.univ : Set (PrimeSpectrum A)) ⊆ ⋃ p, U p :=
    fun p _ => Set.mem_iUnion.mpr ⟨p, (hB p).2.2.1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  letI flatFamily (i : {p // p ∈ t}) : Module.Flat A (B i.val) := (hB i.val).1
  have hlifts (p : PrimeSpectrum A) :
      ∃ i : {p // p ∈ t}, ∃ q : PrimeSpectrum (B i.val),
        PrimeSpectrum.comap (algebraMap A (B i.val)) q = p := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ p))
    obtain ⟨hjt, q, hq⟩ := Set.mem_iUnion.mp hj
    exact ⟨⟨j, hjt⟩, q, hq⟩
  intro p
  obtain ⟨i, q, hq⟩ := baseChange_splitFamily_covers (fun j : {p // p ∈ t} => B j.val) hlifts p
  letI : Algebra.FinitePresentation A (B i.val) := (hB i.val).2.1
  obtain ⟨M, ⟨e⟩⟩ := (hB i.val).2.2.2
  let T := K ⊗[A] B i.val
  letI : Algebra (B i.val) T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A (B i.val) T := Algebra.TensorProduct.right_isScalarTower
  let b₁ := TauCeti.CommHopfAlgCat.baseChangeTowerIso A T (E := K) H
  let b₂ := TauCeti.CommHopfAlgCat.baseChangeTowerIso A T (E := B i.val) H
  refine ⟨CommAlgCat.of K T, inferInstance, ?_, ⟨q, hq⟩, M, ⟨?_⟩⟩
  · infer_instance
  · exact b₁ ≪≫ b₂.symm ≪≫
      (TauCeti.CommHopfAlgCat.baseChangeFunctor (K := T)).mapIso e ≪≫
        CommHopfAlgCat.isoMk (MonoidAlgebra.scalarTensorBialgEquiv (B i.val) T)

end LocalDensityMass.Foundations.ConradB35
