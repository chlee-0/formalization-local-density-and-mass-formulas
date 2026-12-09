import LocalDensityMass.Foundations.Representations.AffineRegularPointRepresentation
import LocalDensityMass.Foundations.Representations.CharacteristicTwoUnipotence
import LocalDensityMass.Foundations.FiniteGroups.CyclicPrimeExclusion

/-! Finite-dimensional faithful representations of geometric
point groups and nilpotence in every characteristic-two representation.
No closed group-scheme embedding or scheme unipotence is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass

/-- Constructed finite-dimensional point representation; no such certificate is an input. -/
structure FiniteLinearPointRepresentation (k G : Type u) [Field k] [Group G] where
  space : Type u
  additive : AddCommGroup space
  scalar : Module k space
  finite : Module.Finite k space
  hom : G →* Module.End k space
  faithful : Function.Injective hom
attribute [instance] FiniteLinearPointRepresentation.additive FiniteLinearPointRepresentation.scalar
  FiniteLinearPointRepresentation.finite

namespace FiniteLinearPointRepresentation
variable {k G H : Type u} [Field k] [Group G] [Group H]

/-- Proper source-target point equivalence transports the entire representation. -/
def transport (V : FiniteLinearPointRepresentation k G) (e : H ≃* G) :
    FiniteLinearPointRepresentation k H where
  space := V.space
  additive := V.additive
  scalar := V.scalar
  finite := V.finite
  hom := V.hom.comp e.toMonoidHom
  faithful := V.faithful.comp e.injective

/-- The regular operators are invertible, with inverse the group inverse. -/
def units (V : FiniteLinearPointRepresentation k G) : G →* (Module.End k V.space)ˣ where
  toFun g := ⟨V.hom g,V.hom g⁻¹,
    by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩
  map_one' := Units.ext (map_one V.hom)
  map_mul' g h := Units.ext (map_mul V.hom g h)

theorem units_val (V : FiniteLinearPointRepresentation k G) (g : G) :
    ↑(V.units g) = V.hom g := rfl

theorem units_injective (V : FiniteLinearPointRepresentation k G) : Function.Injective V.units := by
  intro g h he
  exact V.faithful (congrArg Units.val he)

attribute [local instance] Over.cartesianMonoidalCategory
variable (k)
variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Every affine finite-type group has an finite faithful field-point
representation from its entire coordinate ring and group law. -/
def regular : FiniteLinearPointRepresentation k (AffineEtaleReduction.affine (A := k) k ⟶ E) := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType E
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) := GrpObj.ofIso (ComponentAffine.globalIso E)
  letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso (ComponentAffine.globalIso E)
  letI : IsMonHom (ComponentAffine.globalIso E).symm.hom :=
    show IsMonHom (ComponentAffine.globalIso E).inv from inferInstance
  let e := ScalarFiber.postIsoPoints (ComponentAffine.globalIso E) (AffineEtaleReduction.affine (A := k) k)
  refine { space := AffineRegularPoints.carrier (k := k) R
           additive := inferInstance
           scalar := inferInstance
           finite := AffineRegularPoints.carrier_finite (k := k) R
           hom := (AffineRegularPoints.representation (k := k) R).comp e.toMonoidHom
           faithful := (AffineRegularPoints.representation_injective (k := k) R).comp e.injective }

variable (K : Type u) [Field K] [Algebra k K]

/-- Both scalar projections identify proper field-fibre point groups. -/
def fieldPoints :
    letI : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E) :=
      Functor.grpObjObj (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K))
    (AffineEtaleReduction.affine (A := K) K ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj E) ≃*
        (AffineEtaleReduction.affine (A := k) K ⟶ E) := by
  let d := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  let X := AffineEtaleReduction.affine (A := K) K
  letI : GrpObj ((Over.pullback d).obj E) := Functor.grpObjObj (F := Over.pullback d)
  let eX : AffineEtaleReduction.affine (A := k) K ≅ Over.mk (X.hom ≫ d) := by
    apply ScalarFiber.testMapIso
    change Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))
    rw [← Spec.map_comp]
    rfl
  exact (ScalarFiber.testPointsMulEquiv d E X).trans (ScalarFiber.preIsoPoints E eX)

/-- Faithful finite-dimensional representation of the same K points,
with field-pullback geometry. No finite/algebraic/closed K assumption. -/
def field : FiniteLinearPointRepresentation K (AffineEtaleReduction.affine (A := k) K ⟶ E) := by
  let d := GroupFiberNeighborhood.scalarBaseMap (A := k) K
  let E' := (Over.pullback d).obj E
  letI : GrpObj E' := Functor.grpObjObj (F := Over.pullback d)
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  let e := AffineFieldFlat.fieldIso K E
  letI : IsAffine ((Over.forget _).obj (AffineEtaleReduction.affine (A := K) (R ⊗[k] K))) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (R ⊗[k] K))))
  letI : IsAffine E'.left := IsAffine.of_isIso ((Over.forget _).mapIso e).hom
  letI : LocallyOfFiniteType E'.hom :=
    by
      change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd E.hom d)
      infer_instance
  exact (regular K E').transport (fieldPoints k E K).symm
end FiniteLinearPointRepresentation
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance unipotentRepresentationSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

/-- U supplies every affine/finite-type hypothesis of the faithful finite-dimensional K-point representation, for every field K/kappa. -/
def reducedKernelGeometricRepresentation
    (K : Type u) [Field K] [Algebra κ K] :
    FiniteLinearPointRepresentation K
      (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) := by
  letI : IsAffine (L.residualReducedKernelObject D m hm).left :=
    (L.residualReducedKernel_geometry D m hm).1
  letI : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
    (L.residualReducedKernel_geometry D m hm).2.1
  exact FiniteLinearPointRepresentation.field κ (L.residualReducedKernelObject D m hm) K

/-- Every representation of same geometric U points in ANY K-algebra
has nilpotent difference from1. The same 2-power order gives the exponent. -/
theorem reducedKernelPoint_representation_unipotent
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (B : Type u) [Ring B] [Algebra K B]
    (ρ : (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) →* B)
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r ∧ (ρ x-1)^(2^r) = 0 ∧ IsNilpotent (ρ x-1) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  obtain ⟨r,hr⟩ := L.residualReducedKernelPoint_order_two_pow D m hm K x
  have hx : x^(2^r) = 1 := by rw [← hr,pow_orderOf_eq_one]
  have hp := CharacteristicTwoUnipotence.representation_pow (k := K) ρ x r hx
  exact ⟨r,hr,hp,⟨2^r,hp⟩⟩

/-- The finite faithful geometric point representation is pointwise
unipotent, retaining exact source order/exponent and every hom value. -/
theorem reducedKernelGeometricRepresentation_unipotent
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    let V := L.reducedKernelGeometricRepresentation D m hm K
    ∃ r : ℕ, orderOf x = 2^r ∧ (V.hom x-1)^(2^r) = 0 ∧ IsNilpotent (V.hom x-1) :=
  L.reducedKernelPoint_representation_unipotent D m hm K _
    (L.reducedKernelGeometricRepresentation D m hm K).hom x
end LocalDensityMass.BasedLattice
