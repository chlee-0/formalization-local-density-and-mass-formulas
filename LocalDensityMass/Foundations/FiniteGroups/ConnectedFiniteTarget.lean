import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupAlgebraBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGeometricSplit
import LocalDensityMass.Geometry.Components.ComponentSchemes.SplitComponentUniversal

/-! Entire maps from connected reduced affine schemes to finite targets are
constant after a rational anchor. The finite target may be nonreduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.ConnectedFiniteTarget
open AffineEtaleReduction
variable {K R S : Type u} [Field K] [IsAlgClosed K]
  [CommRing R] [Algebra K R] [Module.Finite K R]
  [CommRing S] [Algebra K S] [IsReduced S] [ConnectedSpace (PrimeSpectrum S)]

/-- The whole map kills the entire nilradical. Residue splitting and
connected components then force every receiving coefficient to be scalar. -/
theorem scalar_range (φ : R →ₐ[K] S) (r : R) : ∃ a : K, algebraMap K S a = φ r := by
  classical
  letI : Subsingleton (ConnectedComponents (PrimeSpectrum S)) := ⟨fun x y => by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe y
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [PreconnectedSpace.connectedComponent_eq_univ,PreconnectedSpace.connectedComponent_eq_univ]⟩
  let B := R ⧸ nilradical R
  letI : IsReduced B := ReducedAffineGroup.ringReduced R
  letI : IsArtinianRing B := IsArtinianRing.of_finite K B
  letI := Fintype.ofFinite (MaximalSpectrum B)
  let e := Homeomorph.refl (PrimeSpectrum S)
  let a := FiniteEtaleGeometric.reducedSplit (K := K) (R := B)
  let ψ := ReducedCoordinates.factor φ
  let f := SplitComponentUniversal.factor e (ψ.comp a.symm.toAlgHom)
  let c : ConnectedComponents (PrimeSpectrum S) :=
    ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty (PrimeSpectrum S)))
  let z := a (Ideal.Quotient.mk (nilradical R) r)
  refine ⟨f z c,?_⟩
  have hf : f z = algebraMap K (ConnectedComponents (PrimeSpectrum S) → K) (f z c) := by
    funext d
    exact congrArg (f z) (Subsingleton.elim d c)
  have he := AlgHom.congr_fun (SplitComponentUniversal.comparison_factor e (ψ.comp a.symm.toAlgHom)) z
  change SplitComponentUniversal.comparison e (f z) = ψ (a.symm z) at he
  rw [hf,AlgHom.commutes] at he
  dsimp only [z] at he
  rw [a.symm_apply_apply] at he
  exact he.trans (AlgHom.congr_fun (ReducedCoordinates.factor_comp φ) r)

/-- A rational evaluation reflects all scalar coefficients of each
finite-algebra map. No image or constancy certificate is received. -/
theorem algHom_eq (φ ψ : R →ₐ[K] S) (ε : S →ₐ[K] K)
    (h : ε.comp φ = ε.comp ψ) : φ = ψ := by
  apply AlgHom.ext
  intro r
  obtain ⟨a,ha⟩ := scalar_range φ r
  obtain ⟨b,hb⟩ := scalar_range ψ r
  have hab : a = b := by
    calc
      a = ε (φ r) := by rw [← ha,AlgHom.commutes]; rfl
      _ = ε (ψ r) := AlgHom.congr_fun h r
      _ = b := by rw [← hb,AlgHom.commutes]; rfl
  rw [← ha,← hb,hab]

attribute [local instance] Over.cartesianMonoidalCategory
variable {X E : Over (NaiveOrthogonal.Base (A := K))}
  [IsAffine X.left] [IsReduced X.left] [ConnectedSpace X.left]
  [IsAffine E.left] [IsFinite E.hom]

/-- One rational anchor determines the entire finite-target scheme map,
including nilpotent target coordinates and arbitrary receiving scheme tests. -/
theorem maps_eq (f g : X ⟶ E) (p : affine (A := K) K ⟶ X)
    (hp : p ≫ f = p ≫ g) : f = g := by
  let R := NaiveOrthogonal.globalRing E
  let S := NaiveOrthogonal.globalRing X
  letI : Module.Finite K R := ComponentAffine.finiteScheme_globalFinite E
  letI : ConnectedSpace (PrimeSpectrum S) :=
    (ComponentAffine.globalIso X).hom.left.homeomorph.surjective.connectedSpace
      (ComponentAffine.globalIso X).hom.left.continuous
  let j := ComponentAffine.globalIso X
  let i := ComponentAffine.globalIso E
  let φ := coordinates R (j.inv ≫ f ≫ i.hom)
  let ψ := coordinates R (j.inv ≫ g ≫ i.hom)
  let ε := coordinates S (p ≫ j.hom)
  have he : ε.comp φ = ε.comp ψ := by
    rw [← coordinates_comp,← coordinates_comp]
    dsimp only [ε]
    rw [affineMap_coordinates]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc,hp,Category.assoc]
  have h := algHom_eq φ ψ ε he
  have hh := (coordinatesEquiv R).injective h
  exact (cancel_epi j.inv).mp ((cancel_mono i.hom).mp (by simpa only [Category.assoc] using hh))
end LocalDensityMass.ConnectedFiniteTarget
