import LocalDensityMass.Foundations.LocalFields.AdicCyclicFamily

/-! Completion of the compatible whole-coordinate family, with full
quotient identities and an order relation detected on every adic quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.CompleteAdicCyclicLift
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  [Algebra.FormallySmooth A R]
  {O : Type u} [CommRing O] [Algebra A O]
  (J : Ideal O) [IsAdicComplete J O]
  (h2 : (2 : O) ∈ J) (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
  (x : AdicCyclicFamily.OrderedPoint (A := A) R J l 0)

def completionCoordinates : R →ₐ[A] AdicCompletion J O :=
  AdicCompletion.liftAlgHom J (AdicCyclicFamily.coefficients R J h2 l hl hne x)
    (fun h => AdicCyclicFamily.coefficients_compatible R J h2 l hl hne x h)

def integralCoordinates : R →ₐ[A] O :=
  ((AdicCompletion.ofAlgEquiv J).symm.restrictScalars A).toAlgHom.comp
    (completionCoordinates R J h2 l hl hne x)

/-- Every old quotient coefficient, including n=0, is the reduction. -/
theorem integralCoordinates_reduction (n : ℕ) :
    (Ideal.Quotient.mkₐ A (J ^ n)).comp (integralCoordinates R J h2 l hl hne x) =
      AdicCyclicFamily.coefficients R J h2 l hl hne x n := by
  ext r
  change Ideal.Quotient.mk (J ^ n)
    ((AdicCompletion.ofAlgEquiv J).symm (completionCoordinates R J h2 l hl hne x r)) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm]
  exact AdicCompletion.evalₐ_liftAlgHom J _ _ n r

def integralPoint : affine (A := A) O ⟶ affine (A := A) R :=
  affineMap (integralCoordinates R J h2 l hl hne x)

theorem integralPoint_reduction (n : ℕ) :
    pointsMap R (Ideal.Quotient.mkₐ A (J ^ n)) (integralPoint R J h2 l hl hne x) =
      affineMap (AdicCyclicFamily.coefficients R J h2 l hl hne x n) := by
  change affineMap (Ideal.Quotient.mkₐ A (J ^ n)) ≫ affineMap _ = _
  rw [← affineMap_comp,integralCoordinates_reduction]

omit [Algebra.FormallySmooth A R] in
/-- All quotient coordinates detect equality on the same complete ring. -/
theorem points_equal_of_all_reductions
    (p q : affine (A := A) O ⟶ affine (A := A) R)
    (h : ∀ n, pointsMap R (Ideal.Quotient.mkₐ A (J ^ n)) p =
      pointsMap R (Ideal.Quotient.mkₐ A (J ^ n)) q) : p = q := by
  apply (coordinatesEquiv R).injective
  ext r
  change coordinates R p r = coordinates R q r
  apply (AdicCompletion.ofAlgEquiv J).injective
  apply AdicCompletion.ext_evalₐ
  intro n
  have hh := congrArg (fun t => coordinates R t r) (h n)
  simpa only [AdicCompletion.ofAlgEquiv_apply,AdicCompletion.evalₐ_of,
    pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp,AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk] using hh

theorem integralPoint_power : (integralPoint R J h2 l hl hne x) ^ l = 1 := by
  apply points_equal_of_all_reductions R J
  intro n
  cases n with
  | zero =>
    apply (coordinatesEquiv R).injective
    ext r
    have ht : J ^ 0 = ⊤ := by rw [pow_zero,Ideal.one_eq_top]
    letI : Subsingleton (O ⧸ J ^ 0) := ht.symm ▸ (inferInstance : Subsingleton (O ⧸ (⊤ : Ideal O)))
    apply Subsingleton.elim
  | succ n =>
    rw [map_pow,integralPoint_reduction,map_one]
    rw [AdicCyclicFamily.coefficients,affineMap_coordinates]
    have hp := pow_orderOf_eq_one (AdicCyclicFamily.family R J h2 l hl hne x n).val
    rw [(AdicCyclicFamily.family R J h2 l hl hne x n).property] at hp
    exact hp

theorem integralPoint_order : orderOf (integralPoint R J h2 l hl hne x) = l := by
  letI : Fact l.Prime := ⟨hl⟩
  apply orderOf_eq_prime (integralPoint_power R J h2 l hl hne x)
  intro he
  have h := congrArg (pointsMap R (Ideal.Quotient.mkₐ A (J ^ 1))) he
  rw [integralPoint_reduction,map_one] at h
  have ho := AdicCyclicFamily.coefficients_positive_order R J h2 l hl hne x 0
  rw [h,orderOf_one] at ho
  exact hl.ne_one ho.symm

include h2 hl hne in
/-- A residue point gives ONE integral exact-order point and all its
quotient values. No complete-lift or compatibility certificate. -/
theorem exists_prime_order_lift
    (p : affine (A := A) (O ⧸ J ^ 1) ⟶ affine (A := A) R) (hp : orderOf p = l) :
    ∃ g : affine (A := A) O ⟶ affine (A := A) R,
      pointsMap R (Ideal.Quotient.mkₐ A (J ^ 1)) g = p ∧ g ^ l = 1 ∧ orderOf g = l := by
  let p' : AdicCyclicFamily.OrderedPoint (A := A) R J l 0 := ⟨p,hp⟩
  refine ⟨integralPoint R J h2 l hl hne p',?_,
    integralPoint_power R J h2 l hl hne p', integralPoint_order R J h2 l hl hne p'⟩
  have h := integralPoint_reduction R J h2 l hl hne p' 1
  simpa only [AdicCyclicFamily.coefficients,AdicCyclicFamily.family,
    affineMap_coordinates] using h

omit [IsAdicComplete J O] in
/-- Exact arbitrary surjective residue maps retain both quotient comparisons. -/
theorem exists_prime_order_lift_of_surjective
    {T : Type u} [CommRing T] [Algebra A T]
    (ρ : O →ₐ[A] T) (hρ : Function.Surjective ρ)
    [IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (htwo : (2 : O) ∈ RingHom.ker ρ.toRingHom)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (x : affine (A := A) T ⟶ affine (A := A) R) (hx : orderOf x = l) :
    ∃ g : affine (A := A) O ⟶ affine (A := A) R,
      pointsMap R ρ g = x ∧ g ^ l = 1 ∧ orderOf g = l := by
  let I := RingHom.ker ρ.toRingHom
  let e := (Ideal.quotientEquivAlgOfEq A (pow_one I)).trans
    (Ideal.quotientKerAlgEquivOfSurjective hρ)
  let x' := pointsMap R e.symm.toAlgHom x
  have ho : orderOf x' = l := by
    exact (orderOf_injective (pointsMap R e.symm.toAlgHom)
      (SquareZeroCyclicLift.pointsMap_injective R e.symm.toAlgHom e.symm.injective) x).trans hx
  obtain ⟨g,hg,hp,he⟩ := exists_prime_order_lift R I htwo l hl hne x' ho
  refine ⟨g,?_,hp,he⟩
  have h := congrArg (pointsMap R e.toAlgHom) hg
  have hc : e.toAlgHom.comp (Ideal.Quotient.mkₐ A (I ^ 1)) = ρ := by
    ext a
    rfl
  have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id A T := by ext a; exact e.apply_symm_apply a
  change affineMap e.toAlgHom ≫ (affineMap (Ideal.Quotient.mkₐ A (I ^ 1)) ≫ g) =
    affineMap e.toAlgHom ≫ (affineMap e.symm.toAlgHom ≫ x) at h
  have hl : affineMap e.toAlgHom ≫ affineMap (Ideal.Quotient.mkₐ A (I ^ 1)) = affineMap ρ :=
    (affineMap_comp (Ideal.Quotient.mkₐ A (I ^ 1)) e.toAlgHom).symm.trans
      (congrArg (fun f : O →ₐ[A] T => affineMap f) hc)
  have hr : affineMap e.toAlgHom ≫ affineMap e.symm.toAlgHom = affineMap (AlgHom.id A T) :=
    (affineMap_comp e.symm.toAlgHom e.toAlgHom).symm.trans
      (congrArg (fun f : T →ₐ[A] T => affineMap f) hid)
  rw [← Category.assoc,hl,← Category.assoc,hr] at h
  have hid' : affineMap (AlgHom.id A T) = 𝟙 (affine (A := A) T) := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of T)) = 𝟙 _
    rw [Spec.map_id]
  rw [hid',Category.id_comp] at h
  exact h
end LocalDensityMass.CompleteAdicCyclicLift
