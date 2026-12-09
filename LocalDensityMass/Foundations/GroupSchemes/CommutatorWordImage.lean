import LocalDensityMass.Foundations.AffineGeometry.Morphisms.DenseConstructibleOpen
import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood
import LocalDensityMass.Foundations.GroupSchemes.ConnectedCommutatorWordClosure

/-! Dense constructible finite word image and its point lifts. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]

/-- Every finite word algebra is finite type,including the empty product. -/
theorem finiteType_wordPower (n : ℕ) : Algebra.FiniteType k (algebra G n) := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  induction n with
  | zero => exact inferInstanceAs (Algebra.FiniteType k k)
  | succ n ih =>
    letI := ih
    change Algebra.FiniteType k (NaiveOrthogonal.globalRing G ⊗[k]
      (NaiveOrthogonal.globalRing G ⊗[k] algebra G n))
    letI : Algebra.FiniteType (NaiveOrthogonal.globalRing G)
        (NaiveOrthogonal.globalRing G ⊗[k] algebra G n) := inferInstance
    letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G ⊗[k] algebra G n) :=
      Algebra.FiniteType.trans (S := NaiveOrthogonal.globalRing G) inferInstance inferInstance
    letI : Algebra.FiniteType (NaiveOrthogonal.globalRing G)
        (NaiveOrthogonal.globalRing G ⊗[k] (NaiveOrthogonal.globalRing G ⊗[k] algebra G n)) := inferInstance
    exact Algebra.FiniteType.trans (S := NaiveOrthogonal.globalRing G) inferInstance inferInstance

/-- Chevalley applies to the entire finite word image. -/
theorem word_image_constructible (n : ℕ) :
    IsConstructible (Set.range (affineMap (wordFactorCoordinates G n)).left) := by
  letI := finiteType_wordPower G n
  letI : LocallyOfFiniteType (affine (A := k) (algebra G n)).hom := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI := (closure_geometry G).1
  letI := (closure_geometry G).2.1
  letI : IsAffine (affine (A := k) (algebra G n)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (algebra G n))))
  exact AffineGroupFlatNeighborhood.image_constructible (affineMap (wordFactorCoordinates G n))

/-- Injective coordinates give density, without asserting point surjectivity. -/
theorem word_image_dense (n : ℕ) (hn : Function.Injective (wordFactorCoordinates G n)) :
    DenseRange (affineMap (wordFactorCoordinates G n)).left := by
  change DenseRange (PrimeSpectrum.comap (wordFactorCoordinates G n).toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot (wordFactorCoordinates G n).toRingHom).mp hn]
  exact bot_le

/-- ONE finite word image contains a nonempty dense open of same C. -/
theorem exists_word_open : ∃ n : ℕ, ∃ U : (closureObject G).left.Opens,
    (U : Set (closureObject G).left).Nonempty ∧ Dense (U : Set (closureObject G).left) ∧
      (U : Set (closureObject G).left) ⊆ Set.range (affineMap (wordFactorCoordinates G n)).left := by
  letI := closure_integral G
  obtain ⟨n,hn⟩ := exists_injective_wordFactor G
  obtain ⟨U,ho,hu,hs⟩ := ConstructibleDense.exists_open _ (word_image_constructible G n)
    (word_image_dense G n hn)
  exact ⟨n,⟨U,ho⟩,hu,ho.dense hu,hs⟩

/-- Every closed-field point in that image lifts with its whole coordinate equation. -/
theorem word_image_point_lift (n : ℕ) (ε : closureAlgebra G →ₐ[k] k)
    (hε : GeometricImagePoint.prime ε ∈ Set.range (affineMap (wordFactorCoordinates G n)).left) :
    ∃ ψ : algebra G n →ₐ[k] k, ψ.comp (wordFactorCoordinates G n) = ε := by
  letI := finiteType_wordPower G n
  exact (GeometricImagePoint.image_iff_lift (wordFactorCoordinates G n) ε).mp hε
end LocalDensityMass.CommutatorWords
