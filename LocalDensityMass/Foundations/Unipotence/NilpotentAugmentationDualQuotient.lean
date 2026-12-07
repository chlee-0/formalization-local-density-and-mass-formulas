import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Dual-number quotient from a nonzero nilpotent augmentation ideal.
The cotangent functional and the entire algebra homomorphism are constructed. -/
noncomputable section
namespace LocalDensityMass.NilpotentAugmentationDualQuotient
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
  (ε : R →ₐ[K] K)

def difference : R →ₗ[K] RingHom.ker ε.toRingHom where
  toFun x := ⟨x - algebraMap K R (ε x),by change ε (x-algebraMap K R (ε x))=0; simp⟩
  map_add' x y := by
    apply Subtype.ext
    change (x+y)-algebraMap K R (ε (x+y)) =
      (x-algebraMap K R (ε x)) + (y-algebraMap K R (ε y))
    rw [map_add,map_add]
    ring
  map_smul' a x := by
    apply Subtype.ext
    change a • x-algebraMap K R (ε (a • x)) = a • (x-algebraMap K R (ε x))
    rw [map_smul]
    simp only [Algebra.smul_def,smul_eq_mul,map_mul,Algebra.algebraMap_self,RingHom.id_apply]
    ring

@[simp]
theorem difference_algebraMap (a : K) : difference ε (algebraMap K R a) = 0 := by
  apply Subtype.ext
  change algebraMap K R a-algebraMap K R (ε (algebraMap K R a))=0
  rw [show ε (algebraMap K R a)=a from ε.commutes a,sub_self]

@[simp]
theorem difference_of_mem (x : RingHom.ker ε.toRingHom) : difference ε x.val = x := by
  apply Subtype.ext
  change x.val-algebraMap K R (ε x.val)=x.val
  rw [show ε x.val=0 from x.property,map_zero,sub_zero]

def cotangent : R →ₗ[K] (RingHom.ker ε.toRingHom).Cotangent :=
  ((RingHom.ker ε.toRingHom).toCotangent.restrictScalars K).comp (difference ε)

@[simp]
theorem cotangent_algebraMap (a : K) : cotangent ε (algebraMap K R a) = 0 := by
  change (RingHom.ker ε.toRingHom).toCotangent (difference ε (algebraMap K R a))=0
  rw [difference_algebraMap,map_zero]

@[simp]
theorem cotangent_of_mem (x : RingHom.ker ε.toRingHom) :
    cotangent ε x.val = (RingHom.ker ε.toRingHom).toCotangent x := by
  change (RingHom.ker ε.toRingHom).toCotangent (difference ε x.val)=_
  rw [difference_of_mem]

/-- The augmentation difference satisfies Leibniz in the whole cotangent quotient. -/
theorem cotangent_mul (x y : R) :
    cotangent ε (x*y) = ε x • cotangent ε y + ε y • cotangent ε x := by
  let I := RingHom.ker ε.toRingHom
  let q : I →ₗ[K] I.Cotangent := I.toCotangent.restrictScalars K
  change q (difference ε (x*y)) = ε x • q (difference ε y) + ε y • q (difference ε x)
  rw [← map_smul q (ε x) (difference ε y),
    ← map_smul q (ε y) (difference ε x),← map_add]
  apply (I.toCotangent_eq).mpr
  have he : (difference ε (x*y)).val -
      (↑(ε x • difference ε y + ε y • difference ε x) : R) =
      (difference ε x).val * (difference ε y).val := by
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower]
    change (x*y-algebraMap K R (ε (x*y))) -
      (ε x • (y-algebraMap K R (ε y)) + ε y • (x-algebraMap K R (ε x))) =
      (x-algebraMap K R (ε x))*(y-algebraMap K R (ε y))
    simp only [Algebra.smul_def,map_mul]
    ring
  rw [he,pow_two]
  exact Ideal.mul_mem_mul (difference ε x).property (difference ε y).property

/-- The algebra homomorphism to the dual numbers. -/
def quotient (φ : (RingHom.ker ε.toRingHom).Cotangent →ₗ[K] K) :
    R →ₐ[K] TrivSqZeroExt K K :=
  AlgHom.ofLinearMap
    { toFun := fun x => ⟨ε x,φ (cotangent ε x)⟩
      map_add' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change ε (x+y)=ε x+ε y
          exact map_add ε x y
        · change φ (cotangent ε (x+y))=φ (cotangent ε x)+φ (cotangent ε y)
          rw [map_add,map_add]
      map_smul' := by
        intro a x
        apply TrivSqZeroExt.ext
        · change ε (a • x)=a * ε x
          exact map_smul ε a x
        · change φ (cotangent ε (a • x))=a * φ (cotangent ε x)
          rw [map_smul,map_smul]
          rfl }
    (by
      apply TrivSqZeroExt.ext
      · exact map_one ε
      · change φ (cotangent ε 1)=0
        have h1 : cotangent ε 1=0 := by
          simpa only [map_one] using cotangent_algebraMap ε 1
        rw [h1,map_zero])
    (by
      intro x y
      apply TrivSqZeroExt.ext
      · exact map_mul ε x y
      · change φ (cotangent ε (x*y)) = ε x * φ (cotangent ε y) + φ (cotangent ε x) * ε y
        rw [cotangent_mul,map_add,map_smul,map_smul]
        simp [smul_eq_mul,mul_comm])

@[simp]
theorem quotient_fst (φ : (RingHom.ker ε.toRingHom).Cotangent →ₗ[K] K) (x : R) :
    (quotient ε φ x).fst = ε x := rfl

/-- A functional taking value1 on a cotangent class makes the whole map onto. -/
theorem quotient_surjective (φ : (RingHom.ker ε.toRingHom).Cotangent →ₗ[K] K)
    (v : RingHom.ker ε.toRingHom) (hv : φ ((RingHom.ker ε.toRingHom).toCotangent v)=1) :
    Function.Surjective (quotient ε φ) := by
  intro z
  refine ⟨algebraMap K R z.fst + z.snd • v.val,?_⟩
  apply TrivSqZeroExt.ext
  · change ε (algebraMap K R z.fst + z.snd • v.val)=z.fst
    simp [show ε v.val=0 from v.property]
  · change φ (cotangent ε (algebraMap K R z.fst + z.snd • v.val))=z.snd
    simp only [map_add,map_smul,cotangent_algebraMap,cotangent_of_mem,
      map_zero,zero_add,hv,smul_eq_mul,mul_one]

/-- Nonzero cotangent class and functional, without finite dimension or FG. -/
theorem exists_quotient
    (hn : IsNilpotent (RingHom.ker ε.toRingHom))
    (hI : RingHom.ker ε.toRingHom ≠ ⊥) :
    ∃ f : R →ₐ[K] TrivSqZeroExt K K, Function.Surjective f ∧ ∀ x, (f x).fst=ε x := by
  let I := RingHom.ker ε.toRingHom
  have hs : ¬ Subsingleton I.Cotangent := by
    intro hs
    exact hI ((I.cotangent_subsingleton_iff.mp hs).eq_zero_of_isNilpotent hn)
  letI : Nontrivial I.Cotangent := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨u,hu⟩ := exists_ne (0 : I.Cotangent)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hu
  obtain ⟨v,hv⟩ := I.toCotangent_surjective u
  exact ⟨quotient ε φ,quotient_surjective ε φ v (by rw [hv]; exact hφ),fun _ => rfl⟩
end LocalDensityMass.NilpotentAugmentationDualQuotient
