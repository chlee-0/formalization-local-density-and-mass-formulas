import LocalDensityMass.LocalDensity.Odd.WeightedGramAction
import Mathlib.RingTheory.FinitePresentation

/-! The finite presentation of the divided Gram stabilizer. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The independent block entries and one variable for the inverse determinant. -/
abbrev StabilizerPolynomial := MvPolynomial (Option J.EntryIndex) A

/-- The universal block family on the independent entries. -/
def universalStabilizerBlocks : J.BlockCoordinates J.StabilizerPolynomial :=
  fun i j a b => MvPolynomial.X (some (⟨i, a⟩, ⟨j, b⟩))

/-- The divided Gram equations and the single inverse determinant equation. -/
def stabilizerRelation : Option J.EntryIndex → J.StabilizerPolynomial
  | none => MvPolynomial.X none * MvPolynomial.rename some J.weightedUnitPolynomial - 1
  | some p => J.blockEntries (J.dividedGram J.universalStabilizerBlocks - J.originalDividedGram) p

def stabilizerRelationIdeal : Ideal J.StabilizerPolynomial :=
  Ideal.span (Set.range J.stabilizerRelation)

/-- The representing algebra of the divided Gram stabilizer. -/
abbrev GramStabilizerAlgebra := J.StabilizerPolynomial ⧸ J.stabilizerRelationIdeal

def stabilizerQuotient : J.StabilizerPolynomial →ₐ[A] J.GramStabilizerAlgebra :=
  Ideal.Quotient.mkₐ A J.stabilizerRelationIdeal

/-- The image of a presentation variable in the representing algebra. -/
def stabilizerVariable (p : Option J.EntryIndex) : J.GramStabilizerAlgebra :=
  J.stabilizerQuotient (MvPolynomial.X p)

theorem gramStabilizerAlgebra_finitePresentation :
    Algebra.FinitePresentation A J.GramStabilizerAlgebra := by
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_span (Set.finite_range J.stabilizerRelation)

variable {R : Type*} [CommRing R] [Algebra A R]
  {T : Type*} [CommRing T] [Algebra A T]

private theorem map_originalGram (f : R →ₐ[A] T) :
    J.mapBlocks f (J.originalDividedGram : J.BlockCoordinates R) = J.originalDividedGram := by
  simp only [originalDividedGram, J.map_dividedGram, J.map_blockIdentity]

private def universalEvaluation (f : J.StabilizerPolynomial →ₐ[A] R) : J.BlockCoordinates R :=
  J.mapBlocks f J.universalStabilizerBlocks

private theorem eval_gramRelation (f : J.StabilizerPolynomial →ₐ[A] R)
    (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
    f (J.stabilizerRelation (some (⟨i, a⟩, ⟨j, b⟩))) =
      J.dividedGram (J.universalEvaluation f) i j a b - J.originalDividedGram i j a b := by
  change f (J.dividedGram J.universalStabilizerBlocks i j a b -
    J.originalDividedGram i j a b) = _
  rw [map_sub]
  change J.mapBlocks f (J.dividedGram J.universalStabilizerBlocks) i j a b -
    J.mapBlocks f J.originalDividedGram i j a b = _
  change _ = J.dividedGram (J.mapBlocks f J.universalStabilizerBlocks) i j a b - _
  rw [J.map_dividedGram, J.map_originalGram]

private theorem eval_inverseRelation (f : J.StabilizerPolynomial →ₐ[A] R) :
    f (J.stabilizerRelation none) =
      f (MvPolynomial.X none) * J.weightedUnitDet (J.universalEvaluation f) - 1 := by
  have h : f.comp (MvPolynomial.rename some) =
      MvPolynomial.aeval (J.blockEntries (J.universalEvaluation f)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩
    change f (MvPolynomial.rename some (MvPolynomial.X (⟨i, a⟩, ⟨j, b⟩))) =
      (MvPolynomial.aeval (J.blockEntries (J.universalEvaluation f))) (MvPolynomial.X (⟨i, a⟩, ⟨j, b⟩))
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rfl
  have he := congrArg (fun g : MvPolynomial J.EntryIndex A →ₐ[A] R =>
    g J.weightedUnitPolynomial) h
  change f (MvPolynomial.rename some J.weightedUnitPolynomial) =
    MvPolynomial.aeval (J.blockEntries (J.universalEvaluation f)) J.weightedUnitPolynomial at he
  rw [J.aeval_weightedUnitPolynomial] at he
  simp only [stabilizerRelation, map_sub, map_mul, map_one, he]

private theorem quotient_relation_zero (f : J.GramStabilizerAlgebra →ₐ[A] R)
    (p : Option J.EntryIndex) : (f.comp J.stabilizerQuotient) (J.stabilizerRelation p) = 0 := by
  have h : J.stabilizerRelation p ∈ J.stabilizerRelationIdeal :=
    Ideal.subset_span (Set.mem_range_self p)
  change f (Ideal.Quotient.mk J.stabilizerRelationIdeal (J.stabilizerRelation p)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

/-- Evaluate a point of the representing algebra in the stabilizer coordinates. -/
def gramStabilizerHomToPoint (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    {X : J.BlockCoordinates R // J.IsGramStabilizer X} := by
  let g := f.comp J.stabilizerQuotient
  refine ⟨J.universalEvaluation g, ⟨?_, ?_⟩⟩
  · have h := J.quotient_relation_zero f none
    rw [J.eval_inverseRelation, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · funext i j
    ext a b
    have h := J.quotient_relation_zero f (some (⟨i, a⟩, ⟨j, b⟩))
    rw [J.eval_gramRelation, sub_eq_zero] at h
    exact h

theorem gramStabilizerHomToPoint_entry (f : J.GramStabilizerAlgebra →ₐ[A] R)
    (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
    (J.gramStabilizerHomToPoint f).val i j a b =
      f (J.stabilizerVariable (some (⟨i, a⟩, ⟨j, b⟩))) :=
  rfl

theorem gramStabilizerInverseVariable_mul (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    f (J.stabilizerVariable none) * J.weightedUnitDet (J.gramStabilizerHomToPoint f).val = 1 := by
  have h := J.quotient_relation_zero f none
  rw [J.eval_inverseRelation, sub_eq_zero] at h
  exact h

/-- A homomorphism out of the presentation is determined by the block
entries, since the remaining variable must evaluate to the determinant inverse. -/
theorem gramStabilizerHom_ext {f g : J.GramStabilizerAlgebra →ₐ[A] R}
    (h : (J.gramStabilizerHomToPoint f).val = (J.gramStabilizerHomToPoint g).val) : f = g := by
  apply (AlgHom.cancel_right
    (f := J.stabilizerQuotient) (Ideal.Quotient.mkₐ_surjective A J.stabilizerRelationIdeal)).mp
  apply MvPolynomial.algHom_ext
  rintro (_ | ⟨⟨i, a⟩, ⟨j, b⟩⟩)
  · change f (J.stabilizerVariable none) = g (J.stabilizerVariable none)
    have hf := J.gramStabilizerInverseVariable_mul f
    have hg := J.gramStabilizerInverseVariable_mul g
    rw [← h] at hg
    exact left_inv_eq_right_inv hf (by rw [mul_comm]; exact hg)
  · exact congrArg (fun X : J.BlockCoordinates R => X i j a b) h

private def stabilizerPointValues (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    Option J.EntryIndex → R
  | none => ↑(X.property.1.unit⁻¹ : Rˣ)
  | some p => J.blockEntries X.val p

private theorem eval_stabilizerPointValues (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.universalEvaluation (MvPolynomial.aeval (J.stabilizerPointValues X)) = X.val := by
  funext i j
  ext a b
  exact MvPolynomial.aeval_X _ _

private theorem stabilizerPointValues_kills
    (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.stabilizerRelationIdeal ≤ RingHom.ker (MvPolynomial.aeval (J.stabilizerPointValues X)).toRingHom := by
  rw [stabilizerRelationIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  change MvPolynomial.aeval (J.stabilizerPointValues X) (J.stabilizerRelation p) = 0
  rcases p with _ | ⟨⟨i, a⟩, ⟨j, b⟩⟩
  · rw [J.eval_inverseRelation, J.eval_stabilizerPointValues, MvPolynomial.aeval_X, sub_eq_zero]
    change ↑(X.property.1.unit⁻¹ : Rˣ) * J.weightedUnitDet X.val = 1
    exact X.property.1.val_inv_mul
  · rw [J.eval_gramRelation, J.eval_stabilizerPointValues, X.property.2, sub_self]

/-- The homomorphism given by a stabilizer point and its determinant inverse. -/
def gramStabilizerPointToHom (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.GramStabilizerAlgebra →ₐ[A] R :=
  Ideal.Quotient.liftₐ J.stabilizerRelationIdeal
    (MvPolynomial.aeval (J.stabilizerPointValues X))
    (fun _ ha => RingHom.mem_ker.mp (J.stabilizerPointValues_kills X ha))

theorem gramStabilizerHomToPoint_pointToHom
    (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.gramStabilizerHomToPoint (J.gramStabilizerPointToHom X) = X := by
  apply Subtype.ext
  change J.universalEvaluation ((J.gramStabilizerPointToHom X).comp J.stabilizerQuotient) = _
  have h : (J.gramStabilizerPointToHom X).comp J.stabilizerQuotient =
      MvPolynomial.aeval (J.stabilizerPointValues X) := Ideal.Quotient.liftₐ_comp _ _ _
  rw [h]
  exact J.eval_stabilizerPointValues X

theorem gramStabilizerPointToHom_homToPoint (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    J.gramStabilizerPointToHom (J.gramStabilizerHomToPoint f) = f :=
  J.gramStabilizerHom_ext (congrArg Subtype.val (J.gramStabilizerHomToPoint_pointToHom _))

/-- The representing equivalence on each commutative test algebra. -/
def gramStabilizerEquiv :
    (J.GramStabilizerAlgebra →ₐ[A] R) ≃ {X : J.BlockCoordinates R // J.IsGramStabilizer X} where
  toFun := J.gramStabilizerHomToPoint
  invFun := J.gramStabilizerPointToHom
  left_inv := J.gramStabilizerPointToHom_homToPoint
  right_inv := J.gramStabilizerHomToPoint_pointToHom

/-- Entrywise specialization of the divided Gram stabilizer. -/
def mapGramStabilizer (g : R →ₐ[A] T) (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    {Y : J.BlockCoordinates T // J.IsGramStabilizer Y} := by
  refine ⟨J.mapBlocks g X.val, ⟨?_, ?_⟩⟩
  · rw [← J.map_weightedUnitDet]
    exact X.property.1.map g
  · rw [← J.map_dividedGram, X.property.2, J.map_originalGram]

theorem gramStabilizerEquiv_naturality (g : R →ₐ[A] T) (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    J.gramStabilizerEquiv (g.comp f) = J.mapGramStabilizer g (J.gramStabilizerEquiv f) :=
  Subtype.ext rfl

end LocalDensity.Odd.JordanBasis
