import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitIntegralDimension
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.PolynomialPointDimension
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Principal-open dimension comparison using whole integral prime-chain lifts.
Any normalizing embedding used below is explicit; its existence is separate. -/
noncomputable section
open Order
universe u v
namespace LocalDensityMass.PrincipalOpenDimension
variable {R : Type u} [CommRing R]

/-- A chain whose last prime avoids f is wholly detected in the localization. -/
theorem chain_le_localization (f : R) (l : LTSeries (PrimeSpectrum R))
    (hf : f ∉ l.last.asIdeal) :
    (l.length : WithBot ENat) ≤ ringKrullDim (Localization.Away f) := by
  have hav (i : Fin (l.length+1)) : f ∉ (l i).asIdeal := fun h =>
    hf (l.strictMono.monotone (Fin.le_last i) h)
  let t : LTSeries {p : PrimeSpectrum R // Disjoint (Submonoid.powers f : Set R) p.asIdeal} :=
    { length := l.length
      toFun := fun i => ⟨l i,(Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr (hav i)⟩
      step := fun i => l.step i }
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers f) (Localization.Away f)
  exact Order.LTSeries.length_le_krullDim (t.map e.symm e.symm.strictMono)

variable {S : Type v} [CommRing S] [Algebra R S]
/-- Integral going up lifts every chain ending at a prime avoiding the contraction
of the entire principal ideal, and hence detects its height in the open. -/
theorem height_le_localization [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (f : S) (p : PrimeSpectrum R) (n : ℕ) (hp : p.asIdeal.height = n) (a : R)
    (ha : algebraMap R S a ∈ Ideal.span {f}) (hap : a ∉ p.asIdeal) :
    (n : WithBot ENat) ≤ ringKrullDim (Localization.Away f) := by
  obtain ⟨l,hl,hlen0⟩ := Order.exists_series_of_height_eq_coe p
    (p.height_eq_orderHeight.symm.trans hp)
  obtain ⟨P,-,hP,hcon⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := S) l.head.asIdeal (⊥ : Ideal S) (by
      change RingHom.ker (algebraMap R S) ≤ l.head.asIdeal
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp
        (FaithfulSMul.algebraMap_injective R S)]
      exact bot_le)
  letI := hP
  obtain ⟨L,hlen,-,hmap⟩ := IntegralExtensionDimension.lift_chain l P hcon
  have hlast : (PrimeSpectrum.comap (algebraMap R S) L.last) = p := by
    have hL : L.toList.getLast? = some L.last := by
      rw [List.getLast?_eq_getLast_of_ne_nil L.toList_ne_nil,RelSeries.getLast_toList]
    have hl' : l.toList.getLast? = some l.last := by
      rw [List.getLast?_eq_getLast_of_ne_nil l.toList_ne_nil,RelSeries.getLast_toList]
    have h := congrArg (fun xs : List (PrimeSpectrum R) => xs.getLast?) hmap
    simp only [List.getLast?_map,hL,hl',Option.map_some] at h
    exact (Option.some.inj h).trans hl
  have havoid : f ∉ L.last.asIdeal := by
    intro hf
    have ha' := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ha
    apply hap
    change a ∈ (PrimeSpectrum.comap (algebraMap R S) L.last).asIdeal at ha'
    rwa [hlast] at ha'
  simpa [hlen,hlen0] using chain_le_localization f L havoid

/-- A nonzero principal ideal has a nonzero element in its whole contraction. -/
theorem nonzero_contraction [Algebra.IsIntegral R S] [IsDomain S] [Nontrivial R]
    (f : S) (hf : f ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ algebraMap R S a ∈ Ideal.span {f} := by
  have hI : Ideal.span ({f} : Set S) ≠ ⊥ := by
    intro h
    apply hf
    have hm : f ∈ (⊥ : Ideal S) := h ▸ Ideal.subset_span (Set.mem_singleton f)
    exact hm
  obtain ⟨a,ha,ha0⟩ := ((Ideal.span ({f} : Set S)).under R).ne_bot_iff.mp (Ideal.IsIntegral.under_ne_bot R hI)
  exact ⟨a,ha0,ha⟩

end LocalDensityMass.PrincipalOpenDimension

namespace LocalDensityMass.PrincipalOpenDimension
variable {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
  [Algebra k R] [Algebra.FiniteType k R]
/-- Closed-point detection supplies a counit avoiding a nonzero element. -/
theorem counit_avoiding (a : R) (ha : a ≠ 0) :
    ∃ ε : R →ₐ[k] k, ε a ≠ 0 := by
  obtain ⟨ε,hε⟩ := GeometricImagePoint.point_in_locallyClosed (K := k)
    (Z := (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))
    ⟨⟨⊥,inferInstance⟩,by simpa using ha⟩
    (PrimeSpectrum.basicOpen a).isOpen.isLocallyClosed
  exact ⟨ε,hε⟩

variable {S : Type u} [CommRing S] [IsDomain S] [Algebra k S]
/-- The nonzero principal localization has the same dimension as a
specified integral polynomial extension. No normalization existence is asserted. -/
theorem dimension_eq_of_embedding (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] S)
    (hg : Function.Injective g) (hi : g.toRingHom.IsIntegral)
    (f : S) (hf : f ≠ 0) : ringKrullDim (Localization.Away f) = ringKrullDim S := by
  letI := g.toRingHom.toAlgebra
  letI : FaithfulSMul (MvPolynomial (Fin n) k) S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  letI : Algebra.IsIntegral (MvPolynomial (Fin n) k) S := ⟨hi⟩
  obtain ⟨a,ha0,ha⟩ := nonzero_contraction (R := MvPolynomial (Fin n) k) f hf
  obtain ⟨ε,hε⟩ := counit_avoiding (k := k) a ha0
  let p : PrimeSpectrum (MvPolynomial (Fin n) k) :=
    ⟨RationalIdentity.pointIdeal ε,(RationalIdentity.pointIdeal_maximal ε).isPrime⟩
  have hp : p.asIdeal.height = (n : ENat) := by
    simpa [p] using RationalIdentity.polynomial_pointIdeal_height ε
  have hlow := height_le_localization f p n hp a ha (by exact hε)
  have hdim := IntegralExtensionDimension.dimension_eq_of_polynomial_embedding n g hg hi
  refine le_antisymm ?_ (hdim.trans_le hlow)
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers f) (Localization.Away f)
  exact Order.krullDim_le_of_strictMono (fun p => (e p).val)
    (fun _ _ h => e.strictMono h)
end LocalDensityMass.PrincipalOpenDimension

namespace LocalDensityMass.PrincipalOpenDimension
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
variable {k S : Type u} [Field k] [IsAlgClosed k] [CommRing S] [IsDomain S] [Algebra k S]
/-- Every nonempty open has full dimension when its affine domain
has a specified integral polynomial embedding. The embedding remains explicit. -/
theorem open_dimension_eq_of_embedding (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] S)
    (hg : Function.Injective g) (hi : g.toRingHom.IsIntegral)
    (U : (Spec (CommRingCat.of S)).Opens) (hU : (U : Set (Spec (CommRingCat.of S))).Nonempty) :
    topologicalKrullDim U.toScheme = topologicalKrullDim (Spec (CommRingCat.of S)) := by
  obtain ⟨x,hx⟩ := hU
  obtain ⟨_,⟨f,rfl⟩,hxf,hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have hf : f ≠ 0 := by
    intro h
    change f ∉ x.asIdeal at hxf
    exact hxf (h ▸ Ideal.zero_mem x.asIdeal)
  let V : (Spec (CommRingCat.of S)).Opens := PrimeSpectrum.basicOpen f
  let e : V.toScheme ≅ Spec (CommRingCat.of (Localization.Away f)) :=
    basicOpenIsoSpecAway (R := CommRingCat.of S) f
  have hdim : topologicalKrullDim V.toScheme = topologicalKrullDim (Spec (CommRingCat.of S)) :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
        ((dimension_eq_of_embedding n g hg hi f hf).trans
          (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S).symm))
  let i : V.toScheme ⟶ U.toScheme := (Spec (CommRingCat.of S)).homOfLE (show V ≤ U from hfU)
  exact le_antisymm U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
    (hdim.symm.trans_le i.isOpenEmbedding.isInducing.topologicalKrullDim_le)
end LocalDensityMass.PrincipalOpenDimension
