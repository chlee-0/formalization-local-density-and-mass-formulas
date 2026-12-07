import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingGroup
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates
import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent

/-! Canonical evaluation on the same primitive module.
Coordinate generation supplies surjectivity, not injectivity or finite generation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.PrimitiveEnvelopingEvaluation
open PrimitiveFrobeniusCoordinates
universe u
variable (k R : Type u) [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]

abbrev CoordinateAlgebra := FrobeniusEnvelopingAlgebra.Coordinate k (Carrier k R) (frobenius k R)

def evaluation : CoordinateAlgebra k R →ₐ[k] R :=
  FrobeniusEnvelopingAlgebra.lift (k := k) (frobenius k R) (Carrier k R).subtype (fun _ => rfl)

theorem evaluation_generator (r : Carrier k R) :
    evaluation k R (FrobeniusEnvelopingAlgebra.generator k (Carrier k R) (frobenius k R) r) = r :=
  FrobeniusEnvelopingAlgebra.lift_generator (k := k) _ _ _ r

theorem evaluation_surjective {I : Type} (r : I → Carrier k R)
    (hg : Algebra.adjoin k (Set.range fun i => (r i : R)) = ⊤) :
    Function.Surjective (evaluation k R) := by
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro x ⟨i,rfl⟩
  exact ⟨FrobeniusEnvelopingAlgebra.generator k _ _ (r i),evaluation_generator k R (r i)⟩

/-- Affine scheme map, without receiving-ring restrictions. -/
def affineMap : AffineEtaleReduction.affine (A := k) R ⟶
    AffineEtaleReduction.affine (A := k) (CoordinateAlgebra k R) :=
  AffineEtaleReduction.affineMap (evaluation k R)

theorem affineMap_closed {I : Type} (r : I → Carrier k R)
    (hg : Algebra.adjoin k (Set.range fun i => (r i : R)) = ⊤) :
    IsClosedImmersion (affineMap k R).left :=
  IsClosedImmersion.spec_of_surjective _ (evaluation_surjective k R r hg)

variable (X : Over (NaiveOrthogonal.Base (A := k)))
/-- Every scheme point of U(P) is exactly a linear family respecting Frobenius. -/
def schemeValuesEquiv :
    (X ⟶ AffineEtaleReduction.affine (A := k) (CoordinateAlgebra k R)) ≃
      {f : Carrier k R →ₗ[k] NaiveOrthogonal.globalRing X //
        ∀ r, f (frobenius k R r) = f r ^ 2} :=
  (NaiveOrthogonal.affineOverHomEquiv _ X).trans (FrobeniusEnvelopingAlgebra.valuesEquiv _)

section Group
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  (hδ : Bialgebra.comulAlgHom k R = AffineEtaleReduction.comultiplication (A := k) R)
  (hε : Bialgebra.counitAlgHom k R = AffineEtaleReduction.counit (A := k) R)

include hε in
theorem evaluation_counit :
    (AffineEtaleReduction.counit (A := k) R).comp (evaluation k R) =
      FrobeniusEnvelopingGroup.epsilon k (Carrier k R) (frobenius k R) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) (frobenius k R)
  intro r
  simp only [AlgHom.comp_apply,evaluation_generator,FrobeniusEnvelopingGroup.epsilon_generator]
  rw [← hε]
  exact r.property.counit_eq_zero

include hδ in
theorem evaluation_delta :
    (AffineEtaleReduction.comultiplication (A := k) R).comp (evaluation k R) =
      (Algebra.TensorProduct.map (evaluation k R) (evaluation k R)).comp
        (FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R)) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) (frobenius k R)
  intro r
  simp only [AlgHom.comp_apply,evaluation_generator,FrobeniusEnvelopingGroup.delta_generator,
    map_add,Algebra.TensorProduct.map_tmul,map_one]
  rw [← hδ]
  exact r.property.comul_eq_tmul_add_tmul

include hδ hε in
theorem affineMap_isMonHom :
    letI := FrobeniusEnvelopingGroup.group k (Carrier k R) (frobenius k R)
    IsMonHom (affineMap k R) := by
  letI := FrobeniusEnvelopingGroup.group k (Carrier k R) (frobenius k R)
  exact ComponentAffine.isMonHom_from_coordinates (evaluation k R) _ _
    (FrobeniusEnvelopingGroup.group_unit k _ _) (FrobeniusEnvelopingGroup.group_multiplication_tensor k _ _)
    (evaluation_counit k R hε) (evaluation_delta k R hδ)
end Group
end LocalDensityMass.PrimitiveEnvelopingEvaluation

