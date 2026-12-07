import LocalDensityMass.Geometry.Kernel.SchemeKernel.SquareZeroGroupKernel

/-! Odd cyclic group correction across infinitesimal exponent2 kernels;
formal smoothness supplies the receiving lift, not a torsion-lift certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.CyclicExponentTwoCorrection
variable {G H : Type u} [Group G] [Group H] (f : G →* H)

/-- The correction g^(l+1) keeps the old reduction and kills its l-power
when the congruence defect is an involution. No group splitting assumed. -/
theorem correction (l : ℕ) (hl : Odd l) (g : G) (hx : (f g) ^ l = 1)
    (hk : (g ^ l) ^ 2 = 1) :
    f (g ^ (l + 1)) = f g ∧ (g ^ (l + 1)) ^ l = 1 := by
  constructor
  · rw [map_pow,pow_succ,hx,one_mul]
  · obtain ⟨k,hkodd⟩ := hl
    have he : l + 1 = 2 * (k + 1) := by omega
    calc
      (g ^ (l + 1)) ^ l = (g ^ l) ^ (l + 1) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = ((g ^ l) ^ 2) ^ (k + 1) := by rw [he,pow_mul]
      _ = 1 := by rw [hk,one_pow]
end LocalDensityMass.CyclicExponentTwoCorrection

namespace LocalDensityMass.SquareZeroCyclicLift
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  {C : Type u} [CommRing C] [Algebra A C]

/-- Every lift of a prime-order quotient point is corrected with exact
same reduction and prime order; full coordinates/group law are retained. -/
theorem correct_lift (I : Ideal C) (hI : I ^ 2 = ⊥) (h2 : ∀ a ∈ I, (2 : C) * a = 0)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (g : affine (A := A) C ⟶ affine (A := A) R)
    (hg : orderOf (pointsMap R (Ideal.Quotient.mkₐ A I) g) = l) :
    pointsMap R (Ideal.Quotient.mkₐ A I) (g ^ (l + 1)) =
      pointsMap R (Ideal.Quotient.mkₐ A I) g ∧
      (g ^ (l + 1)) ^ l = 1 ∧ orderOf (g ^ (l + 1)) = l := by
  let f := pointsMap R (Ideal.Quotient.mkₐ A I)
  have hx : (f g) ^ l = 1 := hg ▸ pow_orderOf_eq_one (f g)
  have hd : f (g ^ l) = 1 := by rw [map_pow,hx]
  have hk := SquareZeroGroupKernel.square_eq_one R I hI h2 (g ^ l) hd
  obtain ⟨hc,hp⟩ := CyclicExponentTwoCorrection.correction f l (hl.eq_two_or_odd'.resolve_left hne) g hx hk
  have hn : g ^ (l + 1) ≠ 1 := by
    intro h
    have hh : f g = 1 := hc.symm.trans (h ▸ f.map_one)
    rw [hh,orderOf_one] at hg
    exact hl.ne_one hg.symm
  letI : Fact l.Prime := ⟨hl⟩
  exact ⟨hc,hp,orderOf_eq_prime hp hn⟩

/-- General base-ring full coordinates reflect every injective scalar map. -/
theorem pointsMap_injective {T : Type u} [CommRing T] [Algebra A T]
    (f : C →ₐ[A] T) (hf : Function.Injective f) : Function.Injective (pointsMap R f) := by
  intro p q h
  apply (coordinatesEquiv R).injective
  apply AlgHom.ext
  intro r
  change coordinates R p r = coordinates R q r
  apply hf
  have hh := congrArg (fun p => coordinates R p r) h
  simpa only [pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp,AlgHom.comp_apply] using hh

/-- Formal smoothness supplies an ordinary whole point lift. The power correction supplies the prime-order relation on the same receiving ring. -/
theorem exists_prime_order_lift [Algebra.FormallySmooth A R]
    (I : Ideal C) (hI : I ^ 2 = ⊥) (h2 : ∀ a ∈ I, (2 : C) * a = 0)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (x : affine (A := A) (C ⧸ I) ⟶ affine (A := A) R) (hx : orderOf x = l) :
    ∃ g : affine (A := A) C ⟶ affine (A := A) R,
      pointsMap R (Ideal.Quotient.mkₐ A I) g = x ∧ g ^ l = 1 ∧ orderOf g = l := by
  obtain ⟨q,hq⟩ := Algebra.FormallySmooth.comp_surjective A R I hI (coordinates R x)
  let g := affineMap q
  have hg : pointsMap R (Ideal.Quotient.mkₐ A I) g = x := by
    change affineMap (Ideal.Quotient.mkₐ A I) ≫ affineMap q = x
    rw [← affineMap_comp,hq,affineMap_coordinates]
  have ho : orderOf (pointsMap R (Ideal.Quotient.mkₐ A I) g) = l := hg ▸ hx
  obtain ⟨hc,hp,he⟩ := correct_lift R I hI h2 l hl hne g ho
  exact ⟨g ^ (l + 1),hc.trans hg,hp,he⟩
/-- The whole true surjective reduction has an order-preserving lift
when its full kernel is square-zero/killed by2. No ideal/quotient substitute. -/
theorem exists_prime_order_lift_of_surjective [Algebra.FormallySmooth A R]
    {T : Type u} [CommRing T] [Algebra A T]
    (ρ : C →ₐ[A] T) (hρ : Function.Surjective ρ)
    (hI : (RingHom.ker ρ.toRingHom) ^ 2 = ⊥)
    (h2 : ∀ a ∈ RingHom.ker ρ.toRingHom, (2 : C) * a = 0)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2)
    (x : affine (A := A) T ⟶ affine (A := A) R) (hx : orderOf x = l) :
    ∃ g : affine (A := A) C ⟶ affine (A := A) R,
      pointsMap R ρ g = x ∧ g ^ l = 1 ∧ orderOf g = l := by
  let I := RingHom.ker ρ.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hρ
  let x' := pointsMap R e.symm.toAlgHom x
  have ho : orderOf x' = l := by
    exact (orderOf_injective (pointsMap R e.symm.toAlgHom)
      (pointsMap_injective R e.symm.toAlgHom e.symm.injective) x).trans hx
  obtain ⟨g,hg,hp,he⟩ := exists_prime_order_lift R I hI h2 l hl hne x' ho
  refine ⟨g,?_,hp,he⟩
  have h := congrArg (pointsMap R e.toAlgHom) hg
  have hc : e.toAlgHom.comp (Ideal.Quotient.mkₐ A I) = ρ := by
    ext a
    rfl
  have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id A T := by ext a; exact e.apply_symm_apply a
  change affineMap e.toAlgHom ≫ (affineMap (Ideal.Quotient.mkₐ A I) ≫ g) =
    affineMap e.toAlgHom ≫ (affineMap e.symm.toAlgHom ≫ x) at h
  have hl : affineMap e.toAlgHom ≫ affineMap (Ideal.Quotient.mkₐ A I) = affineMap ρ :=
    (affineMap_comp (Ideal.Quotient.mkₐ A I) e.toAlgHom).symm.trans
      (congrArg (fun f : C →ₐ[A] T => affineMap f) hc)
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
end LocalDensityMass.SquareZeroCyclicLift
