import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineCommutatorWords
import LocalDensityMass.Foundations.FlatDescent.ClosedFieldTensorDomain
import LocalDensityMass.Foundations.GroupSchemes.ConnectedGroupIrreducibleCore
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Milne6.20(a):finite stabilization of the whole commutator
word kernels. No descending-chain assertion for arbitrary ideals is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]

/-- Smooth connected affine group is integral over the closed field. -/
theorem ambient_integral : IsIntegral G.left := by
  letI : IsNoetherian G.left :=
    { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of k)) G.hom inferInstance inferInstance) }
  letI : Algebra.Smooth k (NaiveOrthogonal.globalRing G) := AffineReducedField.global_smooth G
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing G) := SmoothFieldReduced.reduced (K := k)
  letI : IsReduced ((Over.forget _).obj (affine (A := k) (NaiveOrthogonal.globalRing G))) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (NaiveOrthogonal.globalRing G))))
  letI : IsReduced G.left :=
    isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso G)).hom
  letI : IrreducibleSpace G.left := ConnectedGroupIrreducible.irreducible G
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Every finite word source has domain coordinates,including n=0. -/
theorem isDomain_wordAlgebra (n : ℕ) : IsDomain (algebra G n) := by
  letI := ambient_integral G
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  induction n with
  | zero => exact inferInstanceAs (IsDomain k)
  | succ n ih =>
    letI := ih
    letI := ClosedFieldTensor.domain (k := k) (R := NaiveOrthogonal.globalRing G) (S := algebra G n)
    exact ClosedFieldTensor.domain (k := k) (R := NaiveOrthogonal.globalRing G)
      (S := NaiveOrthogonal.globalRing G ⊗[k] algebra G n)

/-- The same finite product scheme is integral,through both coordinate inverses. No receiving source geometry premise. -/
theorem isIntegral_wordPower (n : ℕ) : IsIntegral (power G n).left := by
  letI := isDomain_wordAlgebra G n
  letI : IsIntegral ((Over.forget _).obj (affine (A := k) (algebra G n))) :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (algebra G n))))
  exact IsIntegral.of_isIso ((Over.forget _).mapIso (wordProductIso G n)).hom

/-- Prime kernel of the entire word morphism, without taking a radical. -/
theorem ideal_prime (n : ℕ) : (ideal G n).IsPrime := by
  letI := isDomain_wordAlgebra G n
  exact RingHom.ker_isPrime (coordinates G n).toRingHom

theorem ideal_finite (n : ℕ) : (ideal G n).FiniteHeight := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing G) := Algebra.FiniteType.isNoetherianRing k _
  infer_instance

def kernelHeight (n : ℕ) : ℕ := (ideal G n).height.toNat

/-- Finite prime height is established BEFORE conversion to naturals. -/
theorem kernelHeight_cast (n : ℕ) : (kernelHeight G n : ENat) = (ideal G n).height := by
  letI := ideal_prime G n
  letI := ideal_finite G n
  exact ENat.natCast_toNat (Ideal.height_ne_top_of_isPrime (I := ideal G n))

/-- Finite extremum of the word kernels. -/
theorem exists_minimum_height : ∃ n : ℕ, ∀ m : ℕ, kernelHeight G n ≤ kernelHeight G m := by
  classical
  let P : ℕ → Prop := fun h => ∃ n, kernelHeight G n = h
  have hex : ∃ h, P h := ⟨kernelHeight G 0,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec hex
  exact ⟨n,fun m => by rw [hn]; exact Nat.find_min' hex ⟨m,rfl⟩⟩

/-- A minimum height forces every later whole ideal to equal it. -/
theorem eventual_eq_of_minimum (n : ℕ)
    (hn : ∀ m, kernelHeight G n ≤ kernelHeight G m) (m : ℕ) (hm : n ≤ m) :
    ideal G m = ideal G n := by
  letI := ideal_prime G m
  letI := ideal_finite G m
  apply Ideal.eq_of_le_of_height_le (ideal G m) (ideal_antitone G hm)
  rw [← kernelHeight_cast G n,← kernelHeight_cast G m]
  exact_mod_cast hn m

/-- Common vanishing ideal of all finite commutator words. -/
def intersection : Ideal (NaiveOrthogonal.globalRing G) := ⨅ n, ideal G n

/-- The whole infinite intersection is OWN ONE finite word kernel. -/
theorem exists_stable_kernel : ∃ n : ℕ, intersection G = ideal G n ∧
    ∀ m : ℕ, n ≤ m → ideal G m = ideal G n := by
  obtain ⟨n,hn⟩ := exists_minimum_height G
  have he := eventual_eq_of_minimum G n hn
  refine ⟨n,le_antisymm (iInf_le _ n) (le_iInf (fun m => ?_)),he⟩
  rw [← he (max n m) (le_max_left _ _)]
  exact ideal_antitone G (le_max_right _ _)

/-- A positive length is always available,also for the unit/commutative cases. -/
theorem exists_positive_stable_kernel : ∃ n : ℕ, 0 < n ∧ intersection G = ideal G n ∧
    ∀ m : ℕ, n ≤ m → ideal G m = ideal G n := by
  obtain ⟨n,hn,he⟩ := exists_stable_kernel G
  refine ⟨max n 1,lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),?_,?_⟩
  · exact hn.trans (he _ (le_max_left _ _)).symm
  · intro m hm
    exact (he _ ((le_max_left _ _).trans hm)).trans (he _ (le_max_left _ _)).symm

/-- The entire common ideal is prime;nilpotents were never discarded. -/
theorem intersection_prime : (intersection G).IsPrime := by
  obtain ⟨n,hn,_⟩ := exists_stable_kernel G
  rw [hn]
  exact ideal_prime G n

/-- Coordinate quotient of the ambient Gamma algebra. -/
abbrev closureAlgebra := NaiveOrthogonal.globalRing G ⧸ intersection G

abbrev closureObject : Over (NaiveOrthogonal.Base (A := k)) := affine (A := k) (closureAlgebra G)

def closureInclusion : closureObject G ⟶ G :=
  affineMap (Ideal.Quotient.mkₐ k (intersection G)) ≫ (ComponentAffine.globalIso G).inv

theorem closure_closed : IsClosedImmersion (closureInclusion G).left := by
  letI : IsClosedImmersion (affineMap (Ideal.Quotient.mkₐ k (intersection G))).left :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  letI : IsClosedImmersion (ComponentAffine.globalIso G).inv.left := by
    change IsClosedImmersion G.left.isoSpec.inv
    infer_instance
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Quotient coordinates of the same closed inclusion. -/
theorem closure_coordinates : AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
    (closureInclusion G ≫ (ComponentAffine.globalIso G).hom) =
      Ideal.Quotient.mkₐ k (intersection G) := by
  simp only [closureInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id,coordinates_affineMap]

/-- A word factors through the same closed object for every n. -/
def wordFactorCoordinates (n : ℕ) : closureAlgebra G →ₐ[k] algebra G n :=
  Ideal.Quotient.liftₐ (intersection G) (coordinates G n) (fun r hr => (show intersection G ≤ ideal G n from iInf_le _ n) hr)

def wordFactor (n : ℕ) : power G n ⟶ closureObject G :=
  (wordProductIso G n).inv ≫ affineMap (wordFactorCoordinates G n)

/-- Entire word triangle, not a geometric-point equality. -/
theorem wordFactor_triangle (n : ℕ) : wordFactor G n ≫ closureInclusion G = word G n := by
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  simp only [wordFactor,closureInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← affineMap_comp]
  have h : (wordFactorCoordinates G n).comp (Ideal.Quotient.mkₐ k (intersection G)) = coordinates G n := by
    ext r
    rfl
  rw [h,coordinates,affineMap_coordinates]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

/-- Closure domain,derived from the stabilized prime ideal. -/
theorem closure_domain : IsDomain (closureAlgebra G) := by
  letI := intersection_prime G
  infer_instance

theorem closure_integral : IsIntegral (closureObject G).left := by
  letI := closure_domain G
  exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (closureAlgebra G))))

/-- Affine finite-type integral geometry of the same whole quotient. -/
theorem closure_geometry : IsAffine (closureObject G).left ∧
    LocallyOfFiniteType (closureObject G).hom ∧ IsIntegral (closureObject G).left := by
  letI := closure_closed G
  letI : LocallyOfFiniteType (closureObject G).hom := by
    rw [← (closureInclusion G).w]
    infer_instance
  exact ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of (closureAlgebra G)))),
    inferInstance,closure_integral G⟩

/-- At an finite word length, the factor is schematically dense. -/
theorem exists_injective_wordFactor : ∃ n : ℕ, Function.Injective (wordFactorCoordinates G n) := by
  obtain ⟨n,hn,_⟩ := exists_stable_kernel G
  refine ⟨n,?_⟩
  apply (RingHom.injective_iff_ker_eq_bot (f := (wordFactorCoordinates G n).toRingHom)).mpr
  apply bot_unique
  intro x hx
  change x = 0
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (intersection G) x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [hn]
  exact hx
end LocalDensityMass.CommutatorWords
