import LocalDensityMass.Foundations.Smoothness.LiftableReduction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Product equations for a reduction center over the residue field.
Surjectivity of the scalar reduction is essential here. No comparison with the
full unramified liftable-point center is asserted. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass

/-- Separating field-valued evaluations also separate tensor products. The
field is the scalar field, rather than an arbitrary extension field. -/
theorem tensor_zero_of_evaluations {k C : Type*} [Field k] [CommRing C] [Algebra k C]
    {ι : Type*} (e : ι → C →ₐ[k] k)
    (he : ∀ c : C, (∀ i, e i c = 0) → c = 0) (z : C ⊗[k] C)
    (hz : ∀ i j, Algebra.TensorProduct.lift (e i) (e j)
      (fun _ _ => Commute.all _ _) z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis k C
  let p (i : ι) : C ⊗[k] C →ₗ[k] C :=
    (TensorProduct.lid k C).toLinearMap.comp
      (TensorProduct.map (e i).toLinearMap (LinearMap.id))
  have hp (i : ι) : p i z = 0 := by
    apply he
    intro j
    have hmap : (e j).toLinearMap.comp (p i) =
        (Algebra.TensorProduct.lift (e i) (e j) (fun _ _ => Commute.all _ _)).toLinearMap := by
      ext a c
      simp [p, Algebra.smul_def]
    exact (LinearMap.congr_fun hmap z).trans (hz i j)
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext t
  simp only [map_zero, Finsupp.zero_apply]
  apply he
  intro i
  have hcoord : (e i).toLinearMap.comp
      ((Finsupp.lapply t).comp (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap) =
      (b.coord t).comp (p i) := by
    ext a c
    simp [p, Module.Basis.coord_apply, mul_comm]
  exact (LinearMap.congr_fun hcoord z).trans (by rw [LinearMap.comp_apply, hp, map_zero])

namespace NaiveOrthogonal.FlatGroup.LiftableReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable {O K : Type u} [CommRing O] [Algebra A O] [Field K] [Algebra A K]
variable (ρ : O →ₐ[A] K) (hK : Function.Surjective (algebraMap A K))

/-- The scalar residue field acts on the center quotient, with its
kernel annihilation derived from the defining evaluations. -/
def centerResidueMap : K →+* CenterRing H F ρ :=
  (algebraMap A K).liftOfSurjective hK ⟨algebraMap A (CenterRing H F ρ), by
    intro a ha
    change algebraMap A (CenterRing H F ρ) a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (scalar_mem_ideal H F ρ a ha)⟩

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerResidueMap_scalar (a : A) :
    centerResidueMap H F ρ hK (algebraMap A K a) =
      algebraMap A (CenterRing H F ρ) a :=
  RingHom.liftOfSurjective_comp_apply _ _ _ a

def centerResidueAlgebra : Algebra K (CenterRing H F ρ) :=
  (centerResidueMap H F ρ hK).toAlgebra

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem centerResidueTower :
    letI := centerResidueAlgebra H F ρ hK
    IsScalarTower A K (CenterRing H F ρ) := by
  letI := centerResidueAlgebra H F ρ hK
  exact IsScalarTower.of_algebraMap_eq (fun a => (centerResidueMap_scalar H F ρ hK a).symm)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The defining evaluations separate the quotient. -/
theorem centerPoint_separates (c : CenterRing H F ρ)
    (hc : ∀ x : Point H F O, centerPoint H F ρ x c = 0) : c = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_ideal H F ρ r).mpr hc

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Scalar surjectivity proves the compatibility needed to change tensor base. -/
theorem centerTensorCompatible :
    letI := centerResidueAlgebra H F ρ hK
    TensorProduct.CompatibleSMul A K (CenterRing H F ρ) (CenterRing H F ρ) := by
  letI := centerResidueAlgebra H F ρ hK
  letI := centerResidueTower H F ρ hK
  constructor
  intro k c d
  obtain ⟨a, rfl⟩ := hK k
  simp only [IsScalarTower.algebraMap_smul]
  exact TensorProduct.smul_tmul a c d

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
include hK in
/-- Pair evaluations detect every element of the product coordinate
ring. No tensor-separation certificate is supplied by the caller. -/
theorem centerTensor_separates (z : CenterRing H F ρ ⊗[A] CenterRing H F ρ)
    (hz : ∀ x y : Point H F O, Algebra.TensorProduct.lift
      (centerPoint H F ρ x) (centerPoint H F ρ y) (fun _ _ => Commute.all _ _) z = 0) :
    z = 0 := by
  letI : Module A (CenterRing H F ρ) := inferInstance
  letI := centerResidueAlgebra H F ρ hK
  letI := centerResidueTower H F ρ hK
  letI := centerTensorCompatible H F ρ hK
  let E : CenterRing H F ρ ⊗[K] CenterRing H F ρ ≃ₐ[A]
      CenterRing H F ρ ⊗[A] CenterRing H F ρ :=
    Algebra.TensorProduct.equivOfCompatibleSMul A K A
      (CenterRing H F ρ) (CenterRing H F ρ)
  let e (x : Point H F O) := (centerPoint H F ρ x).extendScalarsOfSurjective hK
  have he : ∀ c, (∀ x, e x c = 0) → c = 0 := centerPoint_separates H F ρ
  have hzero : E.symm z = 0 := tensor_zero_of_evaluations e he _ (by
    intro x y
    have hmap : (Algebra.TensorProduct.lift (e x) (e y) (fun _ _ => Commute.all _ _)).restrictScalars A =
        (Algebra.TensorProduct.lift (centerPoint H F ρ x) (centerPoint H F ρ y)
          (fun _ _ => Commute.all _ _)).comp (E.toAlgHom.restrictScalars A) := by
      apply AlgHom.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => rfl
      | add s t hs ht => simp only [map_add, hs, ht]
    have hh := AlgHom.congr_fun hmap (E.symm z)
    exact hh.trans (by simpa using hz x y))
  exact E.symm.injective (by simpa using hzero)

include hK in
/-- The comultiplication actually vanishes after both center quotients. This
is a coordinate-ring product equation, not merely a test on pairs of points. -/
theorem comultiplication_center_zero {r : CoordinateRing H F}
    (hr : r ∈ ideal H F ρ) :
    Algebra.TensorProduct.map (centerQuotient H F ρ) (centerQuotient H F ρ)
      (comultiplication H F r) = 0 := by
  apply centerTensor_separates H F ρ hK
  intro x y
  have hm : (Algebra.TensorProduct.lift (centerPoint H F ρ x) (centerPoint H F ρ y)
      (fun _ _ => Commute.all _ _)).comp
      (Algebra.TensorProduct.map (centerQuotient H F ρ) (centerQuotient H F ρ)) =
      Algebra.TensorProduct.lift (evaluation H F ρ x) (evaluation H F ρ y)
        (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext
    · ext c; rfl
    · ext d; rfl
  exact (AlgHom.congr_fun hm (comultiplication H F r)).trans
    (comultiplication_zero H F ρ hr x y)

/-- Descended product coordinates on the closed residue center. -/
def centerComultiplication : CenterRing H F ρ →ₐ[A]
    CenterRing H F ρ ⊗[A] CenterRing H F ρ :=
  Ideal.Quotient.liftₐ _
    ((Algebra.TensorProduct.map (centerQuotient H F ρ) (centerQuotient H F ρ)).comp
      (comultiplication H F)) (fun _ hr => comultiplication_center_zero H F ρ hK hr)

@[simp] theorem centerComultiplication_quotient :
    (centerComultiplication H F ρ hK).comp (centerQuotient H F ρ) =
      (Algebra.TensorProduct.map (centerQuotient H F ρ) (centerQuotient H F ρ)).comp
        (comultiplication H F) := by
  ext r
  rfl


/-- Inverse coordinates descend to the same closed center. -/
def centerCoinverse : CenterRing H F ρ →ₐ[A] CenterRing H F ρ :=
  Ideal.Quotient.liftₐ _ ((centerQuotient H F ρ).comp (coinverse H F))
    (fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (coinverse_mem H F ρ hr))

/-- Identity coordinates descend to the scalar residue field. -/
def centerCounit : CenterRing H F ρ →ₐ[A] K :=
  Ideal.Quotient.liftₐ _ ((Algebra.ofId A K).comp (counit H F))
    (fun _ hr => counit_zero H F ρ hr)

variable {T : Type*} [CommRing T] [Algebra A T] [Algebra K T] [IsScalarTower A K T]

/-- Over every residue-field algebra, the closed-center equations cut
out a subgroup of the h closure point group. No flatness on T. -/
def centerPoints : Subgroup (Point H F T) where
  carrier := {x | ∀ r ∈ ideal H F ρ, x.coordinates r = 0}
  one_mem' := by
    intro r hr
    change algebraMap A T (counit H F r) = 0
    rw [IsScalarTower.algebraMap_apply A K T, counit_zero H F ρ hr, map_zero]
  inv_mem' := by
    intro x hx r hr
    exact hx _ (coinverse_mem H F ρ hr)
  mul_mem' := by
    intro x y hx hy r hr
    let fx := Ideal.Quotient.liftₐ (ideal H F ρ) x.coordinates hx
    let fy := Ideal.Quotient.liftₐ (ideal H F ρ) y.coordinates hy
    have hm : (Algebra.TensorProduct.lift fx fy (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.map (centerQuotient H F ρ) (centerQuotient H F ρ)) =
        Algebra.TensorProduct.lift x.coordinates y.coordinates (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext
      · ext c; rfl
      · ext d; rfl
    change Algebra.TensorProduct.lift x.coordinates y.coordinates
      (fun _ _ => Commute.all _ _) (comultiplication H F r) = 0
    rw [← AlgHom.congr_fun hm (comultiplication H F r),
      AlgHom.comp_apply, comultiplication_center_zero H F ρ hK hr, map_zero]

@[simp] theorem mem_centerPoints (x : Point H F T) :
    x ∈ centerPoints H F ρ hK ↔ ∀ r ∈ ideal H F ρ, x.coordinates r = 0 := Iff.rfl

/-- The existing closed-center quotient represents exactly these points,
including points over zero, characteristic-two and nonflat algebras. -/
def centerPointsEquiv : (CenterRing H F ρ →ₐ[A] T) ≃ centerPoints H F ρ hK (T := T) where
  toFun f := ⟨⟨f.comp (centerQuotient H F ρ)⟩, by
    intro r hr
    change f (centerQuotient H F ρ r) = 0
    rw [show centerQuotient H F ρ r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ (ideal H F ρ) x.val.coordinates x.property
  left_inv f := by
    apply AlgHom.ext
    intro c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Point.ext H F
    rfl

/-- The quotient representation commutes literally with scalar algebra maps. -/
theorem centerPointsEquiv_natural {U : Type*} [CommRing U] [Algebra A U]
    [Algebra K U] [IsScalarTower A K U] (f : T →ₐ[A] U)
    (g : CenterRing H F ρ →ₐ[A] T) :
    (centerPointsEquiv H F ρ hK (f.comp g)).val =
      Point.map H F f (centerPointsEquiv H F ρ hK g).val := by
  apply Point.ext H F
  ext r
  rfl

/-- Center point membership is preserved by every residue-compatible algebra map. -/
theorem centerPoints_map {U : Type*} [CommRing U] [Algebra A U]
    [Algebra K U] [IsScalarTower A K U]
    (f : T →ₐ[A] U) {x : Point H F T} (hx : x ∈ centerPoints H F ρ hK) :
    Point.map H F f x ∈ centerPoints H F ρ hK := by
  intro r hr
  change f (x.coordinates r) = 0
  rw [hx r hr, map_zero]

end NaiveOrthogonal.FlatGroup.LiftableReduction

namespace BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- The source DVR's reduction derives the tensor product equation;
no scalar-surjectivity or separation certificate is a public input. -/
theorem integralReduction_comultiplication_center_zero
    (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ∀ r ∈ NaiveOrthogonal.FlatGroup.LiftableReduction.ideal L.gram F (Algebra.ofId A κ),
      Algebra.TensorProduct.map
        (NaiveOrthogonal.FlatGroup.LiftableReduction.centerQuotient L.gram F (Algebra.ofId A κ))
        (NaiveOrthogonal.FlatGroup.LiftableReduction.centerQuotient L.gram F (Algebra.ofId A κ))
        (NaiveOrthogonal.FlatGroup.comultiplication L.gram F r) = 0 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro r hr
  exact NaiveOrthogonal.FlatGroup.LiftableReduction.comultiplication_center_zero
    L.gram F (Algebra.ofId A κ) D.reduction_surjective hr

end BasedLattice
end LocalDensityMass
