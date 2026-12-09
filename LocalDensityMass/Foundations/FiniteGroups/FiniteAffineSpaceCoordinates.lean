import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductCoordinates
import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints

/-! Underlying scheme coordinates for finite products of additive lines.
These are universal product maps, independent of any group law on a source. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
namespace LocalDensityMass.FiniteAffineSpaceCoordinates
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]

abbrev coordinateAlgebra (n : ℕ) : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (AffineSpace (ULift.{u} (Fin n)) (NaiveOrthogonal.Base (A := k)) ↘
    NaiveOrthogonal.Base (A := k))

def polynomialIso (n : ℕ) :
    FiniteAdditiveProductCoordinates.polynomial k n ≅ coordinateAlgebra k n :=
  (ComponentAffine.algebraIso (MvPolynomial.renameEquiv k
    (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n))).trans
    (Over.isoMk (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).symm
      (AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin n)) (CommRingCat.of k)))

def nativeIso (n : ℕ) :
    FiniteAdditiveProductCoordinates.object k n ≅ coordinateAlgebra k n :=
  (FiniteAdditiveProductCoordinates.iso k n).trans (polynomialIso k n)

def zeroUnitIso : FiniteAdditiveProductCoordinates.object k 0 ≅
    𝟙_ (Over (NaiveOrthogonal.Base (A := k))) where
  hom := toUnit _
  inv := Pi.lift (fun i : Fin 0 => i.elim0)
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    exact i.elim0
  inv_hom_id := Subsingleton.elim _ _

/-- A new additive-line coordinate gives the literal successor product. -/
def successorIso (n : ℕ) :
    FiniteAdditiveProductCoordinates.object k n ⊗ AdditiveGroupScheme.object k ≅
      FiniteAdditiveProductCoordinates.object k (n+1) where
  hom := Pi.lift (Fin.cases (snd _ _)
    (fun i => fst _ _ ≫ Pi.π (FiniteAdditiveProductCoordinates.factors k n) i))
  inv := lift (Pi.lift (fun i => Pi.π (FiniteAdditiveProductCoordinates.factors k (n+1)) i.succ))
    (Pi.π (FiniteAdditiveProductCoordinates.factors k (n+1)) 0)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply Pi.hom_ext
      intro i
      simp only [Category.assoc,lift_fst,Pi.lift_comp_π,Fin.cases_succ,Category.id_comp]
    · simp only [Category.assoc,lift_snd,Pi.lift_comp_π,Fin.cases_zero,Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Category.assoc,Pi.lift_comp_π,Fin.cases_zero,lift_snd,Category.id_comp]
    · simp only [Category.assoc,Pi.lift_comp_π,Fin.cases_succ,Category.id_comp]
      rw [← Category.assoc,lift_fst,Pi.lift_comp_π]
end LocalDensityMass.FiniteAffineSpaceCoordinates
