import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelNormalizerFamily
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.SolvableStabilizerDimension
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-! The literal reduced identity component of the intersection of Borels containing the torus. -/

noncomputable section

open TauCeti

universe u

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReducedBorelIntersection

section RadicalTopology

variable {R : Type u} [CommRing R]

/-- Removing nilpotents preserves connectedness of the quotient spectrum. -/
private theorem connectedSpectrum_radical (I : Ideal R)
    (hI : ConnectedSpace (PrimeSpectrum (R ⧸ I))) :
    ConnectedSpace (PrimeSpectrum (R ⧸ I.radical)) := by
  let f : R ⧸ I →+* R ⧸ I.radical := Ideal.Quotient.factor Ideal.le_radical
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective Ideal.le_radical
  have hker : RingHom.ker f ≤ nilradical (R ⧸ I) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : r ∈ I.radical := Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa only [RingHom.mem_ker, f, Ideal.Quotient.factor_mk] using hx)
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
    exact mem_nilradical.mpr ⟨n, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  have he := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ f hf
  have hs : Function.Surjective (PrimeSpectrum.comap f) := by
    apply Set.range_eq_univ.mp
    rw [← he.isClosed_range.closure_eq, PrimeSpectrum.closure_range_comap]
    exact (PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr hker
  exact (he.isEmbedding.toHomeomorphOfSurjective hs).connectedSpace_iff.mpr hI

end RadicalTopology

section BorelIntersection

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) (T : HopfIdeal k G)

/-- The whole intersection of the Borels containing the same torus. -/
def intersectionHopfIdeal : HopfIdeal k G :=
  ⨆ B : BorelNormalizerFamily.borelsContaining G T, B.val

/-- The exact ideal equation needed by the centralizer receiver. -/
theorem intersectionHopfIdeal_toIdeal :
    (intersectionHopfIdeal G T).toIdeal =
      ⨆ B : BorelNormalizerFamily.borelsContaining G T, B.val.toIdeal := by
  rw [intersectionHopfIdeal, HopfIdeal.iSup_toIdeal]

theorem borel_le_intersectionHopfIdeal
    (B : BorelNormalizerFamily.borelsContaining G T) :
    B.val ≤ intersectionHopfIdeal G T := by
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [intersectionHopfIdeal_toIdeal]
  exact le_iSup (fun C : BorelNormalizerFamily.borelsContaining G T => C.val.toIdeal) B

theorem intersectionHopfIdeal_le_torus :
    intersectionHopfIdeal G T ≤ T := by
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [intersectionHopfIdeal_toIdeal]
  exact iSup_le fun B => HopfIdeal.toIdeal_le_toIdeal.mpr B.property.2

/-- Reduce the identity component of the whole intersection. -/
abbrev reducedIdentityHopfIdeal : HopfIdeal k G :=
  SolvableStabilizerDimension.reducedIdeal G (intersectionHopfIdeal G T).identityComponent

theorem reducedIdentityHopfIdeal_toIdeal :
    (reducedIdentityHopfIdeal G T).toIdeal =
      (intersectionHopfIdeal G T).identityComponent.toIdeal.radical :=
  SolvableStabilizerDimension.reducedIdeal_toIdeal G
    (intersectionHopfIdeal G T).identityComponent

theorem intersectionHopfIdeal_le_reducedIdentity :
    intersectionHopfIdeal G T ≤ reducedIdentityHopfIdeal G T := by
  refine (intersectionHopfIdeal G T).le_identityComponent.trans ?_
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [reducedIdentityHopfIdeal_toIdeal]
  exact Ideal.le_radical

/-- The quotient of the ambient coordinate algebra is reduced. -/
theorem reducedIdentity_isReduced :
    _root_.IsReduced (FiniteTypeCommHopfAlgCat.quotient G (reducedIdentityHopfIdeal G T)) := by
  change _root_.IsReduced (G ⧸ (reducedIdentityHopfIdeal G T).toIdeal)
  rw [reducedIdentityHopfIdeal_toIdeal]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (Ideal.radical_isRadical (intersectionHopfIdeal G T).identityComponent.toIdeal)

theorem reducedIdentity_geometricallyConnected :
    geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (reducedIdentityHopfIdeal G T)).obj := by
  apply (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr
  have h := (intersectionHopfIdeal G T).geometricallyConnected_identityComponent
  have hc := geometricallyConnectedCommHopfAlgProperty.connectedSpace (k := k) h
  change ConnectedSpace (PrimeSpectrum (G ⧸ (reducedIdentityHopfIdeal G T).toIdeal))
  rw [reducedIdentityHopfIdeal_toIdeal]
  exact connectedSpectrum_radical (intersectionHopfIdeal G T).identityComponent.toIdeal hc

theorem reducedIdentity_smooth :
    Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G (reducedIdentityHopfIdeal G T)) := by
  let := reducedIdentity_isReduced G T
  exact (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k _)

/-- The torus is contained in the reduced identity component of the Borel intersection. -/
theorem reducedIdentity_le_torus
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G T)) :
    reducedIdentityHopfIdeal G T ≤ T := by
  have hconn := torusCommHopfAlgProperty.geometricallyConnected k _ hT
  have hi := identityComponent_le_of_le (intersectionHopfIdeal_le_torus G T) hconn
  let : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G T) :=
    (smoothCommHopfAlgProperty_iff _).mp (torusCommHopfAlgProperty.smooth k _ hT)
  have hrad : T.toIdeal.IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr (TauCeti.isReduced_of_smooth k _)
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [reducedIdentityHopfIdeal_toIdeal]
  exact hrad.radical_le_iff.mpr (HopfIdeal.toIdeal_le_toIdeal.mpr hi)

/-- The reduced identity component is smooth, geometrically connected and solvable. -/
theorem reducedIdentity_isBorelCandidate
    (B : BorelNormalizerFamily.borelsContaining G T) :
    HopfIdeal.IsBorelCandidate k G (reducedIdentityHopfIdeal G T) := by
  have hB := ((HopfIdeal.isBorelOverAlgClosed_iff k G B.val).mp B.property.1).2.prop
  have hle := (borel_le_intersectionHopfIdeal G T B).trans
    (intersectionHopfIdeal_le_reducedIdentity G T)
  exact (HopfIdeal.isBorelCandidate_iff k G _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mpr (reducedIdentity_smooth G T),
      reducedIdentity_geometricallyConnected G T,
      geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
        (_root_.CommHopfAlgCat.quotientMapOfLe G.obj hle)
        (_root_.CommHopfAlgCat.quotientMapOfLe_surjective G.obj hle)
        hB.geometricallySolvable⟩

end BorelIntersection

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReducedBorelIntersection
