import LocalDensityMass.LocalDensity.Basic.CongruenceCount
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section

namespace LocalDensity

universe u v
variable {A : Type u} {B : Type v} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  (e : A ≃+* B) (π : A) (ϖ : B)

/-- An isomorphism of DVRs identifies the quotients at every depth,
even when the two uniformizers were chosen independently. -/
def congruenceRingEquiv (hπ : Irreducible π) (hϖ : Irreducible ϖ) (r : ℕ) :
    LocalDensityMass.CongruenceRing π r ≃+* LocalDensityMass.CongruenceRing ϖ r :=
  Ideal.quotientEquiv _ _ e (by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (IsDiscreteValuationRing.associated_of_irreducible B hϖ
        ((MulEquiv.irreducible_iff e).mpr hπ)).pow_pow)

variable {n : ℕ}

/-- Transport the entire matrix solution space, without any determinant
restriction, by the induced isomorphism of the congruence rings. -/
def congruenceSolutionsRingEquiv (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (G : Matrix (Fin n) (Fin n) A) (r : ℕ) :
    CongruenceSolutions π G r ≃ CongruenceSolutions ϖ (G.map e) r := by
  let q := congruenceRingEquiv e π ϖ hπ hϖ r
  let f : Matrix (Fin n) (Fin n) (LocalDensityMass.CongruenceRing π r) ≃
      Matrix (Fin n) (Fin n) (LocalDensityMass.CongruenceRing ϖ r) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => q.toEquiv
  let H := G.map (Ideal.Quotient.mk (Ideal.span {π ^ r}))
  have hH : H.map q.toRingHom =
      (G.map e).map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})) := by
    ext i j
    rfl
  apply f.subtypeEquiv
  intro X
  change X.transpose * H * X = H ↔
    (X.map q.toRingHom).transpose *
      ((G.map e).map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r}))) *
      X.map q.toRingHom = _
  have hm : (X.transpose * H * X).map q.toRingHom =
      (X.map q.toRingHom).transpose *
        ((G.map e).map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r}))) *
        X.map q.toRingHom := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hH]
  rw [← hm, ← hH]
  constructor
  · intro h
    rw [h]
  · intro h
    ext i j
    exact q.injective (congrFun (congrFun h i) j)

/-- Equal solution cardinalities at every depth. -/
theorem congruenceCount_eq_of_ringEquiv (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (G : Matrix (Fin n) (Fin n) A) (r : ℕ) :
    congruenceCount π G r = congruenceCount ϖ (G.map e) r :=
  Nat.card_congr (congruenceSolutionsRingEquiv e π ϖ hπ hϖ G r)

/-- Transport the half-normalized density sequence, including the residue
field cardinality and the signed exponent. -/
theorem densitySequence_eq_of_ringEquiv (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (G : Matrix (Fin n) (Fin n) A)
    (κ τ : Type*) [Fintype κ] [Fintype τ] (hq : Fintype.card κ = Fintype.card τ) :
    densitySequence π G κ = densitySequence ϖ (G.map e) τ := by
  funext r
  simp only [densitySequence, unhalvedDensitySequence, hq,
    congruenceCount_eq_of_ringEquiv e π ϖ hπ hϖ G r]

end LocalDensity

namespace LocalDensityMass.BasedLattice

universe u
variable {A B F K : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field K] [Algebra B K] [IsFractionRing B K] {n : ℕ}

/-- Transport the Gram presentation along a compatible isomorphism of the
integer rings and their fraction fields. -/
def mapRingEquiv (L : BasedLattice A F n) (e : A ≃+* B) (f : F ≃+* K)
    (h : ∀ a : A, algebraMap B K (e a) = f (algebraMap A F a)) :
    BasedLattice B K n where
  rank_pos := L.rank_pos
  gram := L.gram.map e
  gram_symmetric := L.gram_symmetric.map _
  generic_det_ne_zero := by
    have hm : (L.gram.map e).map (algebraMap B K) =
        (L.gram.map (algebraMap A F)).map f := by
      ext i j
      exact h (L.gram i j)
    rw [hm]
    change (f.mapMatrix (L.gram.map (algebraMap A F))).det ≠ 0
    rw [← f.map_det]
    exact f.map_ne_zero_iff.mpr L.generic_det_ne_zero

variable [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [Fintype (IsLocalRing.ResidueField A)] [Fintype (IsLocalRing.ResidueField B)]

/-- The local density predicate over a DVR is invariant under compatible
isomorphisms of integer rings and fraction fields, for independently
chosen uniformizers. -/
theorem hasLocalDensity_iff_of_ringEquiv (L : BasedLattice A F n)
    (e : A ≃+* B) (f : F ≃+* K)
    (h : ∀ a : A, algebraMap B K (e a) = f (algebraMap A F a))
    (π : A) (ϖ : B) (hπ : Irreducible π) (hϖ : Irreducible ϖ) (β : ℝ) :
    LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) β ↔
      LocalDensity.HasLocalDensity ϖ (L.mapRingEquiv e f h).gram
        (IsLocalRing.ResidueField B) β := by
  have hq : Fintype.card (IsLocalRing.ResidueField A) =
      Fintype.card (IsLocalRing.ResidueField B) :=
    Fintype.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv
  change LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) β ↔
    LocalDensity.HasLocalDensity ϖ (L.gram.map e) (IsLocalRing.ResidueField B) β
  unfold LocalDensity.HasLocalDensity
  rw [LocalDensity.densitySequence_eq_of_ringEquiv e π ϖ hπ hϖ L.gram _ _ hq]

end LocalDensityMass.BasedLattice
