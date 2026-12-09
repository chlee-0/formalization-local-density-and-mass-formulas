import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.Topology.Separation.Connected

/-! Whole coordinate constancy for connected reduced affine sources with an
rational anchor and zero-dimensional Noetherian affine targets.
The target need not be reduced or smooth. No algebraic closure is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ConnectedZeroDimensionalMap

/-- The map of primes is constant by connectedness and Artinian discreteness. -/
theorem primeMap_constant {R S : Type u} [CommRing R] [CommRing S]
    [PreconnectedSpace (PrimeSpectrum R)] [IsNoetherianRing S]
    (hd : ringKrullDim S = 0) (f : S →+* R) (p q : PrimeSpectrum R) :
    PrimeSpectrum.comap f p = PrimeSpectrum.comap f q := by
  let P := PrimeSpectrum.comap f p
  have h10 : (1 : S) ≠ 0 := by
    intro h
    have hm : (1 : S) ∈ P.asIdeal := by rw [h]; exact P.asIdeal.zero_mem
    exact P.isPrime.one_notMem hm
  letI : Nontrivial S := ⟨⟨1,0,h10⟩⟩
  letI : Ring.KrullDimLE 0 S := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  letI : IsArtinianRing S := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let g := PrimeSpectrum.comap f
  letI : PreconnectedSpace (Set.range g) :=
    Subtype.preconnectedSpace (isPreconnected_range (PrimeSpectrum.continuous_comap f))
  letI : Subsingleton (Set.range g) := PreconnectedSpace.trivial_of_discrete
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨g p,⟨p,rfl⟩⟩ : Set.range g) ⟨g q,⟨q,rfl⟩⟩)

/-- Prime constancy and nilradical detection recover every coefficient.
Only the SOURCE is reduced. The entire target algebra is retained. -/
theorem algebra_factor {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)]
    [IsNoetherianRing S] (hd : ringKrullDim S = 0)
    (ε : R →ₐ[k] k) (f : S →ₐ[k] R) :
    f = (Algebra.ofId k R).comp (ε.comp f) := by
  apply AlgHom.ext
  intro s
  change f s = algebraMap k R (ε (f s))
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply nilpotent_iff_mem_prime.mpr
  intro I hI
  let p₀ : PrimeSpectrum R := PrimeSpectrum.comap ε.toRingHom ⟨⊥,inferInstance⟩
  let d : S := s-algebraMap k S (ε (f s))
  have hz : ε (f d) = 0 := by simp [d]
  have hm : d ∈ (PrimeSpectrum.comap f.toRingHom p₀).asIdeal := by
    change ε (f d) ∈ (⊥ : Ideal k)
    exact Ideal.mem_bot.mpr hz
  rw [← primeMap_constant hd f.toRingHom (⟨I,hI⟩ : PrimeSpectrum R) p₀] at hm
  change f d ∈ I at hm
  simpa only [d,map_sub,AlgHom.commutes] using hm

attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G Z : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsReduced G.left] [ConnectedSpace G.left]

/-- Whole Gamma factorization for a scheme family. No group-law
preservation by f is assumed, and the target may retain nilpotents. -/
theorem coordinate_factor (hd : topologicalKrullDim Z.left = 0) (f : G ⟶ Z) :
    NaiveOrthogonal.globalPullback f =
      (Algebra.ofId k (NaiveOrthogonal.globalRing G)).comp
        ((GroupGammaUnitFibre.counit G).comp (NaiveOrthogonal.globalPullback f)) := by
  letI := ComponentAffine.globalFiniteType Z
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing Z) :=
    Algebra.FiniteType.isNoetherianRing k _
  letI : ConnectedSpace (PrimeSpectrum (NaiveOrthogonal.globalRing G)) :=
    (ComponentAffine.globalIso G).hom.left.homeomorph.surjective.connectedSpace
      (ComponentAffine.globalIso G).hom.left.continuous
  have he := Z.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq Z.left.isoSpec.hom
  have hz : ringKrullDim (NaiveOrthogonal.globalRing Z) = 0 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact he.symm.trans hd
  exact algebra_factor hz (GroupGammaUnitFibre.counit G) (NaiveOrthogonal.globalPullback f)

/-- The base-constant map at the source unit anchor. -/
def anchoredConstant (f : G ⟶ Z) : G ⟶ Z :=
  (ComponentAffine.globalIso G).hom ≫
    AffineEtaleReduction.affineMap
      ((Algebra.ofId k (NaiveOrthogonal.globalRing G)).comp
        ((GroupGammaUnitFibre.counit G).comp (NaiveOrthogonal.globalPullback f))) ≫
    (ComponentAffine.globalIso Z).inv

/-- Equality of the entire scheme morphisms, not merely of point images. -/
theorem anchoredConstant_eq (hd : topologicalKrullDim Z.left = 0) (f : G ⟶ Z) :
    anchoredConstant G Z f = f := by
  apply (cancel_mono (ComponentAffine.globalIso Z).hom).mp
  simp only [anchoredConstant,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← coordinate_factor G Z hd f]
  apply Over.OverMorphism.ext
  exact Scheme.isoSpec_hom_naturality f.left
end LocalDensityMass.ConnectedZeroDimensionalMap
