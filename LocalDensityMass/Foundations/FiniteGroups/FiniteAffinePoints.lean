import LocalDensityMass.Foundations.FiniteGroups.FiniteAlgebraHom
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore

/-! Genuine finite points from finite algebra generators, and the ordinary
kernel/fibre cardinal product of a surjective group homomorphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteAffinePoints
universe u v

attribute [local instance] Over.cartesianMonoidalCategory

/-- Terminal scheme points are finite over a finite field when the
coordinate algebra is finite type, including nonreduced algebras. -/
theorem finitePoints (k R : Type u) [Field k] [Finite k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] :
    Finite (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) := by
  letI := finiteAlgebraHom k R k
  apply Finite.of_injective (fun p => AffineEtaleReduction.coordinates R
    ((ComponentAffine.sameFieldTestIso (k := k)).hom ≫ p))
  intro p q h
  have he := (AffineEtaleReduction.coordinatesEquiv R).injective h
  have hf := congrArg (fun f => (ComponentAffine.sameFieldTestIso (k := k)).inv ≫ f) he
  simpa only [Iso.inv_hom_id_assoc] using hf

/-- Whole source set decomposes into target fibres and the same kernel.
This ordinary equivalence does not assert that the section is a group hom. -/
def kernelProductEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : G ≃ H × f.ker :=
  (Equiv.sigmaFiberEquiv f).symm |>.trans
    ((Equiv.sigmaCongrRight (fun y => MonoidHom.fiberEquivKerOfSurjective hf y)).trans
      (Equiv.sigmaEquivProd H f.ker))

/-- Exact cardinal product; finiteness is separately supplied by finite-type point algebras in the source application. -/
theorem card_kernel_product {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * Nat.card H := by
  rw [Nat.card_congr (kernelProductEquiv f hf), Nat.card_prod, Nat.mul_comm]
end LocalDensityMass.FiniteAffinePoints
