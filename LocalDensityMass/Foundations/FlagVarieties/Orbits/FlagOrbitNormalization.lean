import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitDenseOpenAssembly
import Mathlib.RingTheory.NoetherNormalization

/-! Noether normalization for the orbit charts. -/
noncomputable section

namespace LocalDensityMass.NoetherNormalization

variable {k : Type*} [Field k] {n : ℕ}

/-- There exists some `s ≤ n` and an integral injective algebra homomorphism
from `k[X_0,...,X_(s-1)]` to `k[X_0,...,X_(n-1)]/I` if `I ≠ ⊤`. -/
theorem exists_integral_inj_algHom_of_quotient (I : Ideal (MvPolynomial (Fin n) k))
    (hi : I ≠ ⊤) : ∃ s ≤ n, ∃ g : (MvPolynomial (Fin s) k) →ₐ[k] ((MvPolynomial (Fin n) k) ⧸ I),
    Function.Injective g ∧ g.IsIntegral :=
  _root_.exists_integral_inj_algHom_of_quotient I hi

variable (k R : Type*) [Field k] [CommRing R] [Nontrivial R] [a : Algebra k R]
  [fin : Algebra.FiniteType k R]

/-- **Noether normalization lemma**
For a finitely generated algebra `A` over a field `k`,
there exists a natural number `s` and an injective homomorphism
from `k[X_0, X_1, ..., X_(s-1)]` to `A` such that `A` is integral over `k[X_0, X_1, ..., X_(s-1)]`.
-/
@[stacks 00OW]
theorem exists_integral_inj_algHom_of_fg : ∃ s, ∃ g : (MvPolynomial (Fin s) k) →ₐ[k] R,
    Function.Injective g ∧ g.IsIntegral :=
  _root_.exists_integral_inj_algHom_of_fg k R

end LocalDensityMass.NoetherNormalization

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
universe u
namespace LocalDensityMass.DenseOpenAssembly
variable {k : Type u} [Field k]

/-- Normalization exists for every nonempty integral finite-type affine chart. -/
theorem affine_embeddings (Z : Over (NaiveOrthogonal.Base (A := k)))
    [IsIntegral Z.left] [LocallyOfFiniteType Z.hom] : HasAffinePolynomialEmbeddings Z := by
  intro V hV
  letI : Nonempty V.1.toScheme := ⟨⟨hV.choose,hV.choose_spec⟩⟩
  letI : IsIntegral V.1.toScheme := isIntegral_of_isOpenImmersion V.1.ι
  letI : IsAffine (affineChart Z V).left := V.2
  letI : IsIntegral (affineChart Z V).left := by
    change IsIntegral V.1.toScheme
    infer_instance
  letI : LocallyOfFiniteType (affineChart Z V).hom := by
    change LocallyOfFiniteType (V.1.ι ≫ Z.hom)
    infer_instance
  letI := ComponentAffine.globalFiniteType (affineChart Z V)
  exact NoetherNormalization.exists_integral_inj_algHom_of_fg k _

/-- Every nonempty open has the dimension of the integral locally finite-type Scheme. -/
theorem dimension_open_eq [IsAlgClosed k]
    (Z : Over (NaiveOrthogonal.Base (A := k)))
    [IsIntegral Z.left] [LocallyOfFiniteType Z.hom]
    (U : Z.left.Opens) (hU : (U : Set Z.left).Nonempty) :
    topologicalKrullDim U.toScheme = topologicalKrullDim Z.left :=
  global_open_eq Z (affine_embeddings Z) U hU
end LocalDensityMass.DenseOpenAssembly

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group




/-- The same closure has normalizations of every nonempty affine chart. -/
theorem quotientFieldFlagOrbitClosure_affine_embeddings
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    DenseOpenAssembly.HasAffinePolynomialEmbeddings
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q) := by
  let C := L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q
  letI : IsIntegral C.left := L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  letI : LocallyOfFiniteType C.hom :=
    (L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q).1
  exact DenseOpenAssembly.affine_embeddings C

/-- Unconditional equality for the same closure and orbit image. -/
theorem quotientFieldFlagOrbitClosure_dimension_eq_orbit
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left =
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
  L.quotientFieldFlagOrbitClosure_dimension_eq_orbit_of_affine_embeddings
    D m hm K s bs q
    (L.quotientFieldFlagOrbitClosure_affine_embeddings D m hm K s bs q)

/-- Unconditional strict boundary-vs-orbit drop, including the empty boundary. -/
theorem quotientFieldFlagOrbitBoundary_dimension_lt_orbit
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left <
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
  L.quotientFieldFlagOrbitBoundary_dimension_lt_orbit_of_affine_embeddings
    D m hm K s bs q
    (L.quotientFieldFlagOrbitClosure_affine_embeddings D m hm K s bs q)
end LocalDensityMass.BasedLattice
