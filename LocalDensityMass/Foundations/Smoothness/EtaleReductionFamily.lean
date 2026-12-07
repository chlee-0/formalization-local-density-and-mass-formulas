import LocalDensityMass.Foundations.GroupCentres.ReductionCenterProduct
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Reductions from all finite étale algebras in a fixed field. Tensor products
give common algebras for multiplying lifts. The coordinate ideal is
formed after scalar extension to that field, so its evaluations are scalar
evaluations. Identification with finite unramified local extensions is separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (K : Type u) [Field K] [Algebra A K]

theorem point_map_mul {T U : Type*} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] (φ : T →ₐ[A] U) (x y : Point H F T) :
    Point.map H F φ (x * y) = Point.map H F φ x * Point.map H F φ y :=
  (Point.mapHom H F φ).map_mul x y

/-- Finite étale algebra, field evaluation and integral point.
No common-extension, subgroup, separation or unramified-local certificate. -/
structure Lift where
  O : Type u
  ring : CommRing O
  algebra : Algebra A O
  finite : Module.Finite A O
  etale : Algebra.Etale A O
  reduction : O →ₐ[A] K
  point : Point H F O

attribute [instance] Lift.ring Lift.algebra Lift.finite Lift.etale

def Lift.reduce (x : Lift H F K) : Point H F K :=
  Point.map H F x.reduction x.point

/-- The base algebra provides the identity lift, without extension existence. -/
def identityLift : Lift H F K where
  O := A
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  etale := inferInstance
  reduction := Algebra.ofId A K
  point := 1

@[simp] theorem identityLift_reduce : (identityLift H F K).reduce H F = 1 :=
  (Point.mapHom H F (Algebra.ofId A K)).map_one

def Lift.inverse (x : Lift H F K) : Lift H F K := { x with point := x.point⁻¹ }

@[simp] theorem Lift.inverse_reduce (x : Lift H F K) :
    (x.inverse H F).reduce H F = (x.reduce H F)⁻¹ :=
  (Point.mapHom H F x.reduction).map_inv x.point

/-- A common finite étale algebra is constructed as the tensor product;
there is no chosen compositum or local factor. -/
def Lift.product (x y : Lift H F K) : Lift H F K where
  O := x.O ⊗[A] y.O
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  etale := Algebra.Etale.comp A x.O (x.O ⊗[A] y.O)
  reduction := Algebra.TensorProduct.lift x.reduction y.reduction (fun _ _ => Commute.all _ _)
  point := Point.map H F Algebra.TensorProduct.includeLeft x.point *
    Point.map H F Algebra.TensorProduct.includeRight y.point

@[simp] theorem Lift.product_reduce (x y : Lift H F K) :
    (x.product H F K y).reduce H F = x.reduce H F * y.reduce H F := by
  dsimp only [Lift.reduce, Lift.product]
  rw [point_map_mul]
  congr 1
  · apply Point.ext H F
    ext r
    simp only [Point.map, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · apply Point.ext H F
    ext r
    simp only [Point.map, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Precisely all these reductions, proved closed under group operations. -/
def subgroup : Subgroup (Point H F K) where
  carrier := { y | ∃ x : Lift H F K, x.reduce H F = y }
  one_mem' := ⟨identityLift H F K, identityLift_reduce H F K⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x.product H F K y, x.product_reduce H F K y⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.inverse H F, x.inverse_reduce H F⟩

@[simp] theorem mem_subgroup (y : Point H F K) :
    y ∈ subgroup H F K ↔ ∃ x : Lift H F K, x.reduce H F = y := Iff.rfl

variable {K} {L : Type u} [Field L] [Algebra A L]

/-- Changing the chosen field retains the same finite étale lift. -/
def Lift.map (φ : K →ₐ[A] L) (x : Lift H F K) : Lift H F L :=
  { x with reduction := φ.comp x.reduction }

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem Lift.map_reduce (φ : K →ₐ[A] L) (x : Lift H F K) :
    (x.map H F φ).reduce H F = Point.map H F φ (x.reduce H F) := by
  apply Point.ext H F
  rfl

/-- Field extension gives subgroup inclusion, not equality after base change. -/
theorem map_mem (φ : K →ₐ[A] L) {y : Point H F K} (hy : y ∈ subgroup H F K) :
    Point.map H F φ y ∈ subgroup H F L := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x.map H F φ, x.map_reduce H F φ⟩

/-- Every base-ring point belongs to the family via the finite étale base algebra. -/
def baseLift (x : Point H F A) : Lift H F K where
  O := A
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  etale := inferInstance
  reduction := Algebra.ofId A K
  point := x

theorem base_mem (x : Point H F A) :
    Point.map H F (Algebra.ofId A K) x ∈ subgroup H F K :=
  ⟨baseLift H F x, rfl⟩

/-- Every specified finite étale reduction family is included literally. -/
theorem specified_subgroup_le {O : Type u} [CommRing O] [Algebra A O]
    [Module.Finite A O] [Algebra.Etale A O] (ρ : O →ₐ[A] K) :
    LiftableReduction.subgroup H F ρ ≤ subgroup H F K := by
  rintro y ⟨x, rfl⟩
  exact ⟨⟨O, inferInstance, inferInstance, inferInstance, inferInstance, ρ, x⟩, rfl⟩

/-- Field isomorphisms give an exact family comparison; general extension maps
above give only inclusion. -/
theorem map_mem_iff (φ : K ≃ₐ[A] L) (y : Point H F K) :
    Point.map H F φ.toAlgHom y ∈ subgroup H F L ↔ y ∈ subgroup H F K := by
  constructor
  · intro h
    have hh := map_mem H F φ.symm.toAlgHom h
    have he : Point.map H F φ.symm.toAlgHom (Point.map H F φ.toAlgHom y) = y :=
      (Point.mapEquiv H F φ).left_inv y
    rw [he] at hh
    exact hh
  · exact map_mem H F φ.toAlgHom

variable (K)
abbrev FiberRing := K ⊗[A] CoordinateRing H F

/-- Scalar-field evaluation of the base-changed coordinate ring. -/
def evaluation (x : Lift H F K) : FiberRing H F K →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) (x.reduce H F).coordinates
    (fun _ _ => Commute.all _ _)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem evaluation_tmul (x : Lift H F K) (k : K) (r : CoordinateRing H F) :
    evaluation H F K x (k ⊗ₜ[A] r) = k * x.reduction (x.point.coordinates r) := rfl

/-- Radical equations of the entire finite étale family, over the chosen field. -/
def ideal : Ideal (FiberRing H F K) :=
  ⨅ x : Lift H F K, RingHom.ker (evaluation H F K x)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem mem_ideal (r : FiberRing H F K) :
    r ∈ ideal H F K ↔ ∀ x : Lift H F K, evaluation H F K x r = 0 := by
  simp [ideal, RingHom.mem_ker]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem ideal_isRadical : (ideal H F K).IsRadical := by
  apply Ideal.isRadical_iInf
  intro x
  rw [RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

abbrev CenterRing := FiberRing H F K ⧸ ideal H F K
def quotient : FiberRing H F K →ₐ[K] CenterRing H F K :=
  Ideal.Quotient.mkₐ K (ideal H F K)

instance centerReduced : IsReduced (CenterRing H F K) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (ideal_isRadical H F K)

instance centerFiniteType : Algebra.FiniteType K (CenterRing H F K) := inferInstance

def centerPoint (x : Lift H F K) : CenterRing H F K →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (evaluation H F K x) (fun _ hr => (mem_ideal H F K _).mp hr x)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerPoint_quotient (x : Lift H F K) :
    (centerPoint H F K x).comp (quotient H F K) = evaluation H F K x := by
  ext r
  rfl

instance centerNontrivial : Nontrivial (CenterRing H F K) :=
  (centerPoint H F K (identityLift H F K)).toRingHom.domain_nontrivial

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Separation is derived from the defining quotient, after field base change. -/
theorem centerPoint_separates (c : CenterRing H F K)
    (hc : ∀ x : Lift H F K, centerPoint H F K x c = 0) : c = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ideal H F K r).mpr hc)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem centerTensor_separates (z : CenterRing H F K ⊗[K] CenterRing H F K)
    (hz : ∀ x y : Lift H F K, Algebra.TensorProduct.lift
      (centerPoint H F K x) (centerPoint H F K y) (fun _ _ => Commute.all _ _) z = 0) :
    z = 0 := by
  refine @tensor_zero_of_evaluations K (CenterRing H F K) inferInstance inferInstance
    inferInstance (Lift H F K) (centerPoint H F K) ?_ z ?_
  · exact centerPoint_separates H F K
  · exact hz

variable {K}

/-- Change of the field coefficient in the tensor coordinate ring. -/
def fiberMap (φ : K →ₐ[A] L) : FiberRing H F K →ₐ[A] FiberRing H F L :=
  Algebra.TensorProduct.map φ (AlgHom.id A (CoordinateRing H F))

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem evaluation_fiberMap (φ : K →ₐ[A] L) (x : Lift H F K) (r : FiberRing H F K) :
    evaluation H F L (x.map H F φ) (fiberMap H F φ r) = φ (evaluation H F K x r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r =>
    simp only [fiberMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      evaluation_tmul, map_mul]
    rfl
  | add r s hr hs => simp only [map_add, hr, hs]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Larger field families can impose additional equations: the preimage of
their ideal is contained in the ideal. No formation equality is claimed. -/
theorem fiberMap_ideal_reflects (φ : K →ₐ[A] L) {r : FiberRing H F K}
    (hr : fiberMap H F φ r ∈ ideal H F L) : r ∈ ideal H F K := by
  rw [mem_ideal] at hr ⊢
  intro x
  apply φ.injective
  change φ (evaluation H F K x r) = φ 0
  exact (evaluation_fiberMap H F φ x r).symm.trans
    ((hr (x.map H F φ)).trans (map_zero φ).symm)

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- The reduction, followed by any residue-field extension,
provides the full finite étale algebra family without scalar-surjectivity input. -/
def residueEtaleReductionSubgroup (L : BasedLattice A F n) (D : DyadicBase A κ)
    (K : Type u) [Field K] [Algebra κ K] :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    Subgroup (NaiveOrthogonal.FlatGroup.Point L.gram F K) := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  exact NaiveOrthogonal.FlatGroup.EtaleReduction.subgroup L.gram F K

/-- Canonical ambient residue closure for the finite étale family.
This does not yet identify local unramified extensions or descend the center. -/
def geometricResidueEtaleReductionSubgroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    Subgroup (NaiveOrthogonal.FlatGroup.Point L.gram F (AlgebraicClosure κ)) :=
  residueEtaleReductionSubgroup L D (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
