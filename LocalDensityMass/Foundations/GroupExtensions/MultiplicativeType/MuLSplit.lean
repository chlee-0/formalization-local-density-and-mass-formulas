import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MultiplicativeType
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MuLPolynomial
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.AlgebraicGeometry.Group.Affine

/-! The manuscript's polynomial group over the unramified ring `A'`
is isomorphic to the diagonalizable group `D_{A'}(Z/l)`. The split odd-prime lift uses its primitive-root section.
The hypotheses on powers of the chosen root below belong to the existing
`PolynomialCyclicSplit.schemeGroup` construction. The Hopf algebra is split
independently of these hypotheses, also when `l` is not a unit. The call site
`reduced_kernelno_oddPrimeOrder` obtains the root and its unit differences from
`residualReducedKernelPoint_integral_root_field`.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

open AffineEtaleReduction PolynomialCyclicSplit

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

/-- The coordinate Hopf algebra of `D_A(Z/l)`, on the unlifted cyclic labels. -/
abbrev muLHopf (A : Type u) [CommRing A] (l : ℕ) : CommHopfAlgCat.{u} A :=
  CommHopfAlgCat.of A (MonoidAlgebra A (Multiplicative (ZMod l)))

variable {A : Type u} [CommRing A] (l : ℕ)

/-- The finite cyclic group supplies the character group for the diagonalizable model. -/
theorem muL_isSplit [NeZero l] : IsSplit (muLHopf A l) := by
  let M := ULift.{u} (Multiplicative (ZMod l))
  letI : Group.FG M := Group.fg_iff_monoid_fg.mpr (Monoid.fg_of_finite (M := M))
  let e : Multiplicative (ZMod l) ≃* M := MulEquiv.ulift.symm
  exact ⟨TauCeti.FGCommGrpCat.of M, ⟨CommHopfAlgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv A A e)⟩⟩

/-- The roots-of-unity group is of multiplicative type in the sense of B.1.1. -/
theorem muL_isMultiplicativeType [NeZero l] : IsMultiplicativeType (muLHopf A l) :=
  isMultiplicativeType_of_isSplit (muLHopf A l) (muL_isSplit l)

private abbrev muLAffine := affine (A := A) (muLHopf A l)

private noncomputable def muLAffineGroup : GrpObj (muLAffine (A := A) l) :=
  ((AlgebraicGeometry.hopfSpec (CommRingCat.of A)).obj (op (muLHopf A l))).grp

private theorem muLAffine_counit :
    letI := muLAffineGroup (A := A) l
    AffineEtaleReduction.counit (A := A) (muLHopf A l) =
      Bialgebra.counitAlgHom A (muLHopf A l) := by
  letI := muLAffineGroup (A := A) l
  have h := ComponentAffine.extracted_counit (k := A) (B := muLHopf A l)
  have hs : (η[muLAffine (A := A) l]).left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom A (muLHopf A l)).toRingHom) := rfl
  rw [hs] at h
  have he := Spec.map_injective h.symm
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (muLHopf A l) ⟶ CommRingCat.of A => f x) he

private theorem muLAffine_comultiplication :
    letI := muLAffineGroup (A := A) l
    AffineEtaleReduction.comultiplication (A := A) (muLHopf A l) =
      Bialgebra.comulAlgHom A (muLHopf A l) := by
  letI := muLAffineGroup (A := A) l
  have hs : ComponentAffine.tensorComparison (muLHopf A l) ≫ μ[muLAffine (A := A) l] =
      affineMap (Bialgebra.comulAlgHom A (muLHopf A l)) := by
    apply Over.OverMorphism.ext
    change (pullbackSpecIso A (muLHopf A l) (muLHopf A l)).inv ≫
      (pullbackSpecIso A (muLHopf A l) (muLHopf A l)).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom A (muLHopf A l)).toRingHom) = _
    rw [Iso.inv_hom_id_assoc]
    rfl
  have h := (ComponentAffine.extracted_comultiplication
    (k := A) (B := muLHopf A l)).symm.trans hs
  simpa only [coordinates_affineMap] using congrArg (coordinates (muLHopf A l)) h

variable [NeZero l] [Nontrivial A] (ζ : A) (hζ : ζ ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)))

private theorem muLPolynomial_isMonHom :
    letI := muLAffineGroup (A := A) l
    letI := schemeGroup l ζ hζ hu
    IsMonHom (ComponentAffine.algebraIso (muPolynomialEquiv (A := A) l)).hom := by
  letI := muLAffineGroup (A := A) l
  letI := schemeGroup l ζ hζ hu
  exact ComponentAffine.isMonHom_from_coordinates (muPolynomialEquiv l).toAlgHom
    (PolynomialCyclicSplit.counit (O := A) l)
    (PolynomialCyclicSplit.comultiplication (O := A) l)
    (schemeGroup_unit l ζ hζ hu) (schemeGroup_multiplication l ζ hζ hu)
    (by rw [muLAffine_counit]; exact muPolynomialEquiv_counit l)
    (by rw [muLAffine_comultiplication]; exact muPolynomialEquiv_comultiplication l)

/-- The isomorphism with `D_A(Z/l)` preserves the group law of the
source scheme for the split odd-prime lift. Its scheme map is the relative
spectrum of `muPolynomialEquiv`. -/
def muLGroupIso :
    letI := schemeGroup l ζ hζ hu
    (AlgebraicGeometry.hopfSpec (CommRingCat.of A)).obj (op (muLHopf A l)) ≅
      Grp.mk (scheme (O := A) l) := by
  letI := schemeGroup l ζ hζ hu
  letI := muLAffineGroup (A := A) l
  let e : muLAffine (A := A) l ≅ scheme (O := A) l :=
    ComponentAffine.algebraIso (muPolynomialEquiv (A := A) l)
  have he : IsMonHom e.hom := muLPolynomial_isMonHom (A := A) l ζ hζ hu
  exact @Grp.mkIso' _ _ _ _ _ e
    (muLAffineGroup (A := A) l) (schemeGroup l ζ hζ hu) he

/-- The manuscript's chosen section evaluates the standard cyclic character
of the diagonalizable model at the same primitive root. -/
theorem muL_generator_label :
    coordinates (muLHopf A l)
        (IntegralMuScheme.labelledPoint A l ζ hζ hu (TauCeti.RootsOfUnityGroup.generator l) ≫
          (ComponentAffine.algebraIso (muPolynomialEquiv (A := A) l)).inv)
        (MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator l) 1) = ζ := by
  change coordinates (muLHopf A l)
    (IntegralMuScheme.labelledPoint A l ζ hζ hu _ ≫
      affineMap (muPolynomialEquiv (A := A) l).symm.toAlgHom) _ = _
  rw [← affineMap_coordinates _ (IntegralMuScheme.labelledPoint A l ζ hζ hu _),
    ← affineMap_comp, coordinates_affineMap]
  change coordinates (coordinate (O := A) l) (IntegralMuScheme.labelledPoint A l ζ hζ hu _)
    ((muPolynomialEquiv (A := A) l).symm (MonoidAlgebra.single
      (TauCeti.RootsOfUnityGroup.generator l) 1)) = ζ
  rw [← muPolynomialEquiv_root l, AlgEquiv.symm_apply_apply]
  exact IntegralMuScheme.labelledPoint_generator_root A l ζ hζ hu

end

end LocalDensityMass.Foundations.ConradB35
