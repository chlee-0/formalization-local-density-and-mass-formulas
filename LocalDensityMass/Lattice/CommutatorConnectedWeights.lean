import LocalDensityMass.Foundations.AffineGeometry.Points.ClosedPointCosets
import LocalDensityMass.Lattice.CommutatorWeightStabilizerClosed
import LocalDensityMass.Foundations.AffineGeometry.Points.SchemeSubspacePointStability

/-! Finite closed cosets force same whole-eigenspace stability under G.
All-field stability is promoted through reduced coordinate detection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance connectedWeightGroup : GrpObj (closureObject G) := closureGroup G
local instance connectedWeightInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance connectedWeightAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance connectedWeightCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)

/-- The finite closed-coset cover forces same old point stabilizer to be all G(k). -/
theorem weightStabilizer_eq_top (a : derivedWeights G b r) : weightStabilizer G b r a = ⊤ := by
  letI := ambient_integral G
  letI : (weightStabilizer G b r a).FiniteIndex := weightStabilizer_finiteIndex G b r a
  exact ClosedPointCosets.eq_top_of_closed_finiteIndex G (weightStabilizerClosedSet G b r a)
    (weightStabilizerClosedSet_isClosed G b r a) (weightStabilizer G b r a)
    (weightStabilizerClosedSet_point_iff G b r a)

/-- Every occurring whole weight is fixed by each base-field group point. -/
theorem transportWeight_eq (a : derivedWeights G b r) (g : affine (A := k) k ⟶ G) :
    transportWeight G b r g a = a := by
  have h : g ∈ weightStabilizer G b r a := by rw [weightStabilizer_eq_top]; trivial
  exact h

/-- Entire eigenspace is preserved by every base-field operator. -/
theorem derivedWeight_field_stable (a : derivedWeights G b r) (g : affine (A := k) k ⟶ G) :
    (characterSpace (closureObject G) b ρ a.val).map (fieldAction G b r g).toLinearMap =
      characterSpace (closureObject G) b ρ a.val := by
  apply (mem_weightStabilizer_iff_space G b r a g).mp
  rw [weightStabilizer_eq_top]
  trivial

/-- Ambient smooth connected geometry gives whole defining ideal zero. -/
theorem derivedWeight_ideal_eq_bot (a : derivedWeights G b r) :
    subspaceIdeal G b r (characterSpace (closureObject G) b ρ a.val) = ⊥ := by
  letI := ambient_integral G
  letI : Algebra.FiniteType k (coordinateRing G) := ComponentAffine.globalFiniteType G
  apply subspaceIdeal_eq_bot_of_field_stability G b r _
  exact derivedWeight_field_stable G b r a

/-- The same whole eigenspace is genuinely stable for the ambient coaction. -/
theorem derivedWeight_coaction_stable (a : derivedWeights G b r) :
    CoactionInvariants.Stable (coaction G b r) (characterSpace (closureObject G) b ρ a.val) :=
  coaction_stable_of_ideal_eq_bot G b r _ (derivedWeight_ideal_eq_bot G b r a)

/-- All-scalar points factor through the same closed coefficient scheme. -/
theorem derivedWeight_closed_lift (a : derivedWeights G b r)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    ∃ q : affine (A := k) T ⟶ weightStabilizerClosedObject G b r a,
      q ≫ weightStabilizerClosedInclusion G b r a = p := by
  apply (subspaceClosed_lift_iff G b r _ T p).mpr
  rw [derivedWeight_ideal_eq_bot G b r a]
  exact bot_le
/-- Whole-subspace simplicity makes an occurring eigenspace all of V. -/
theorem simple_derivedWeight_eq_top
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) : characterSpace (closureObject G) b ρ a.val = ⊤ := by
  rcases hsimple _ (derivedWeight_coaction_stable G b r a) with h | h
  · exact False.elim (a.property h)
  · exact h

/-- In the explicit simple case,same C acts by the same character on every scalar test. -/
theorem simple_derivedWeight_all_scalar
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (v : V) (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ closureObject G) (c : T) :
    operators (closureObject G) b ρ T p (c ⊗ₜ[k] v) =
      (c * AffineEtaleReduction.coordinates (coordinateRing (closureObject G))
        (p ≫ (ComponentAffine.globalIso (closureObject G)).hom) a.val.val) ⊗ₜ[k] v := by
  apply characterSpace_all_scalar
  rw [simple_derivedWeight_eq_top G b r hsimple a]
  trivial
end LocalDensityMass.CommutatorWords
