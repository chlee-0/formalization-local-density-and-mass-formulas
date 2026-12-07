import LocalDensityMass.Foundations.GroupSchemes.ProjectiveDehomogenization
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-! Dual symmetric coordinates and whole ordinary-localization comparison.
This does not identify the degree-zero localization or Proj charts. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)

/-- Polynomial coordinates use the DUAL basis. -/
def dualSymmetricEquiv : SymmetricAlgebra k (Module.Dual k V) ≃ₐ[k] MvPolynomial (Fin n) k :=
  SymmetricAlgebra.equivMvPolynomial b.dualBasis

def dualSymmetricCoordinate (i : Fin n) : SymmetricAlgebra k (Module.Dual k V) :=
  SymmetricAlgebra.ι k (Module.Dual k V) (b.dualBasis i)

theorem dualSymmetricEquiv_coordinate (i : Fin n) :
    dualSymmetricEquiv b (dualSymmetricCoordinate b i) = MvPolynomial.X i :=
  SymmetricAlgebra.equivMvPolynomial_ι_apply b.dualBasis i

theorem dualSymmetricEquiv_symm_X (i : Fin n) :
    (dualSymmetricEquiv b).symm (MvPolynomial.X i) = dualSymmetricCoordinate b i :=
  SymmetricAlgebra.equivMvPolynomial_symm_X b.dualBasis i

/-- The intrinsic scalar evaluation of every dual functional. -/
def dualCoordinateEvaluation {R : Type u} [CommRing R] [Algebra k R] (v : Fin n → R) :
    Module.Dual k V →ₗ[k] R := b.dualBasis.constr k v

def symmetricCoordinateEvaluation {R : Type u} [CommRing R] [Algebra k R] (v : Fin n → R) :
    SymmetricAlgebra k (Module.Dual k V) →ₐ[k] R :=
  SymmetricAlgebra.lift (dualCoordinateEvaluation b v)

theorem symmetricCoordinateEvaluation_coordinate {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) :
    symmetricCoordinateEvaluation b v (dualSymmetricCoordinate b i) = v i := by
  simp [symmetricCoordinateEvaluation,dualSymmetricCoordinate,dualCoordinateEvaluation]

/-- Evaluation is the finite dual pairing, not a chosen coordinate certificate. -/
theorem symmetricCoordinateEvaluation_functional {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (ℓ : Module.Dual k V) :
    symmetricCoordinateEvaluation b v (SymmetricAlgebra.ι k (Module.Dual k V) ℓ) =
      ∑ j,ℓ (b j) • v j := by
  simp only [symmetricCoordinateEvaluation,SymmetricAlgebra.lift_ι_apply,
    dualCoordinateEvaluation,Basis.constr_apply_fintype,Basis.equivFun_apply,Basis.dualBasis_repr]

/-- The whole symmetric evaluation commutes with every receiving algebra map. -/
theorem symmetricCoordinateEvaluation_natural {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (v : Fin n → R) :
    f.comp (symmetricCoordinateEvaluation b v) = symmetricCoordinateEvaluation b (f ∘ v) := by
  apply SymmetricAlgebra.algHom_ext
  apply b.dualBasis.ext
  intro i
  change f (symmetricCoordinateEvaluation b v (dualSymmetricCoordinate b i)) =
    symmetricCoordinateEvaluation b (f ∘ v) (dualSymmetricCoordinate b i)
  rw [symmetricCoordinateEvaluation_coordinate,symmetricCoordinateEvaluation_coordinate]
  rfl

/-- Entire symmetric evaluation agrees with the old polynomial evaluation. -/
theorem symmetricCoordinateEvaluation_triangle {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) :
    (MvPolynomial.aeval v).comp (dualSymmetricEquiv b).toAlgHom =
      symmetricCoordinateEvaluation b v := by
  apply SymmetricAlgebra.algHom_ext
  apply b.dualBasis.ext
  intro i
  change MvPolynomial.aeval v (dualSymmetricEquiv b (dualSymmetricCoordinate b i)) =
    symmetricCoordinateEvaluation b v (dualSymmetricCoordinate b i)
  rw [dualSymmetricEquiv_coordinate,MvPolynomial.aeval_X,symmetricCoordinateEvaluation_coordinate]

/-- Every polynomial is retained through the inverse basis isomorphism. -/
theorem symmetricCoordinateEvaluation_inverse {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (p : MvPolynomial (Fin n) k) :
    symmetricCoordinateEvaluation b v ((dualSymmetricEquiv b).symm p) = MvPolynomial.aeval v p := by
  rw [← symmetricCoordinateEvaluation_triangle]
  simp

abbrev symmetricCoordinateLocalization (i : Fin n) :=
  Localization.Away (dualSymmetricCoordinate b i)

/-- Both maps and inverse laws come from the ordinary-localization equivalence. -/
def symmetricLocalizationEquiv (i : Fin n) :
    symmetricCoordinateLocalization b i ≃ₐ[k] standardPolynomialLocalization (k := k) i :=
  IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (dualSymmetricCoordinate b i))
    (T := Submonoid.powers (MvPolynomial.X (R := k) i))
    (symmetricCoordinateLocalization b i) (standardPolynomialLocalization (k := k) i)
    (dualSymmetricEquiv b)
    (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers (dualSymmetricEquiv_coordinate b i))

theorem symmetricLocalizationEquiv_numerator (i : Fin n)
    (p : SymmetricAlgebra k (Module.Dual k V)) :
    symmetricLocalizationEquiv b i (algebraMap _ (symmetricCoordinateLocalization b i) p) =
      algebraMap _ (standardPolynomialLocalization (k := k) i) (dualSymmetricEquiv b p) :=
  IsLocalization.algEquivOfAlgEquiv_eq
    (show Submonoid.map (dualSymmetricEquiv b) (Submonoid.powers (dualSymmetricCoordinate b i)) =
      Submonoid.powers (MvPolynomial.X i) from by
        rw [Submonoid.map_powers]; exact congrArg Submonoid.powers (dualSymmetricEquiv_coordinate b i)) p

/-- Same quotient chart embeds into the ordinary localization of Sym(Vdual). -/
def symmetricChartMap (i : Fin n) : chartRing (k := k) i →ₐ[k] symmetricCoordinateLocalization b i :=
  (symmetricLocalizationEquiv b i).symm.toAlgHom.comp (standardChartMap i)

theorem symmetricChartMap_injective (i : Fin n) : Function.Injective (symmetricChartMap b i) :=
  (symmetricLocalizationEquiv b i).symm.injective.comp (standardChartMap_injective i)

/-- Both chart maps commute with the whole ordinary-localization isomorphism. -/
theorem symmetricChartMap_triangle (i : Fin n) :
    (symmetricLocalizationEquiv b i).toAlgHom.comp (symmetricChartMap b i) = standardChartMap i := by
  ext x
  exact (symmetricLocalizationEquiv b i).apply_symm_apply _

/-- Dual-coordinate ratios in the ordinary symmetric localization. -/
theorem symmetricChartMap_coordinate (i j : Fin n) :
    symmetricChartMap b i (coordinate i j) =
      algebraMap _ (symmetricCoordinateLocalization b i) (dualSymmetricCoordinate b j) *
        inverse (algebraMap _ (symmetricCoordinateLocalization b i) (dualSymmetricCoordinate b i))
          (IsLocalization.Away.algebraMap_isUnit _) := by
  apply (symmetricLocalizationEquiv b i).injective
  have h := congrArg (fun f : chartRing (k := k) i →ₐ[k] standardPolynomialLocalization (k := k) i =>
    f (coordinate i j)) (symmetricChartMap_triangle b i)
  change symmetricLocalizationEquiv b i (symmetricChartMap b i (coordinate i j)) = _ at h
  have hinv : symmetricLocalizationEquiv b i
      (inverse (algebraMap _ (symmetricCoordinateLocalization b i) (dualSymmetricCoordinate b i))
        (IsLocalization.Away.algebraMap_isUnit _)) =
      inverse (symmetricLocalizationEquiv b i
        (algebraMap _ (symmetricCoordinateLocalization b i) (dualSymmetricCoordinate b i)))
        ((IsLocalization.Away.algebraMap_isUnit _).map (symmetricLocalizationEquiv b i).toRingHom) :=
    (inverse_map (symmetricLocalizationEquiv b i).toRingHom _ _).symm
  rw [h,map_mul,hinv]
  simp only [symmetricLocalizationEquiv_numerator,dualSymmetricEquiv_coordinate]
  exact evaluate_coordinate _ _ _ _

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- Coefficient evaluation on the same symmetric ordinary localization. -/
def orbitSymmetricChartLift (i : Fin n) :
    symmetricCoordinateLocalization b i →ₐ[k] coordinateLocalization E b r v i :=
  (orbitStandardChartLift E b r v i).comp (symmetricLocalizationEquiv b i).toAlgHom

theorem orbitSymmetricChart_triangle (i : Fin n) :
    (orbitSymmetricChartLift b E r v i).comp (symmetricChartMap b i) =
      orbitChartEvaluation E b r v i := by
  rw [orbitSymmetricChartLift,AlgHom.comp_assoc,symmetricChartMap_triangle,orbitStandardChart_triangle]

theorem orbitSymmetricChart_scheme_triangle (i : Fin n) :
    affineMap (orbitSymmetricChartLift b E r v i) ≫ affineMap (symmetricChartMap b i) =
      orbitChartMorphism E b r v i := by
  rw [← affineMap_comp,orbitSymmetricChart_triangle]
  rfl

end LocalDensityMass.RepresentationProjectiveCharts
