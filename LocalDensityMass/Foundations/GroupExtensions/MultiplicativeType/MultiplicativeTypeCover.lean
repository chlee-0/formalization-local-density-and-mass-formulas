import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MultiplicativeType
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Choose
import TauCeti.RingTheory.Flat.Pi

/-! Finite affine splitting families for Conrad, Remark B.2.4.

The factorwise splits allow the character group to vary between members.
Faithful flatness of the product suffices to detect exactness using the
product of the cochain modules on these members.
-/

namespace LocalDensityMass.Foundations.ConradB35

universe u

/-- A finite family of flat, split affine base changes, jointly surjective on spectra. -/
theorem exists_finite_splitting_family {A : Type u} [CommRing A]
    {H : CommHopfAlgCat.{u} A} (hH : IsMultiplicativeType H) :
    ∃ (ι : Type u) (_ : Finite ι) (S : ι → CommAlgCat.{u} A),
      (∀ i, Module.Flat A (S i)) ∧
      (∀ p : PrimeSpectrum A, ∃ (i : ι) (q : PrimeSpectrum (S i)),
        PrimeSpectrum.comap (algebraMap A (S i)) q = p) ∧
      (∀ i, IsSplit (TauCeti.CommHopfAlgCat.baseChange (K := S i) H)) := by
  classical
  choose S hS using hH
  let U (p : PrimeSpectrum A) := Set.range (PrimeSpectrum.comap (algebraMap A (S p)))
  have hopen (p : PrimeSpectrum A) : IsOpen (U p) := by
    letI : Module.Flat A (S p) := (hS p).1
    letI : Algebra.FinitePresentation A (S p) := (hS p).2.1
    have h := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := A) (S := S p)
    simpa only [Set.image_univ] using h (Set.univ : Set (PrimeSpectrum (S p))) isOpen_univ
  have hcover : (Set.univ : Set (PrimeSpectrum A)) ⊆ ⋃ p, U p :=
    fun p _ => Set.mem_iUnion.mpr ⟨p, (hS p).2.2.1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨{p // p ∈ t}, inferInstance, fun i => S i.val, fun i => (hS i.val).1, ?_,
    fun i => (hS i.val).2.2.2⟩
  intro p
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ p))
  obtain ⟨hjt, q, hq⟩ := Set.mem_iUnion.mp hj
  exact ⟨⟨j, hjt⟩, q, hq⟩

/-- The product of a finite jointly surjective family of flat algebras is faithfully flat. -/
theorem faithfullyFlat_pi_of_spectrum_cover {A : Type*} [CommRing A]
    {ι : Type*} [Finite ι] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]
    [∀ i, Module.Flat A (S i)]
    (h : ∀ p : PrimeSpectrum A, ∃ (i : ι) (q : PrimeSpectrum (S i)),
      PrimeSpectrum.comap (algebraMap A (S i)) q = p) :
    Module.FaithfullyFlat A (∀ i, S i) := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨i, q, hq⟩ := h p
  refine ⟨PrimeSpectrum.comap (Pi.evalAlgHom A S i).toRingHom q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact hq

end LocalDensityMass.Foundations.ConradB35
