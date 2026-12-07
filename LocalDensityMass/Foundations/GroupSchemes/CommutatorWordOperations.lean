import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineCommutatorWords

/-! Finite-word concatenation,inversion and universal conjugation.
Every equation is an entire morphism equation on arbitrary scheme tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.CommutatorWords
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- Concatenate two tuples. The length m+n allows recursion. -/
def append {X : Over (NaiveOrthogonal.Base (A := k))} :
    (n m : ℕ) → (X ⟶ power G n) → (X ⟶ power G m) → (X ⟶ power G (m+n))
  | 0,_,_,q => q
  | n+1,m,p,q => lift (p ≫ fst _ _) (lift (p ≫ snd _ _ ≫ fst _ _)
      (append n m (p ≫ snd _ _ ≫ snd _ _) q))

/-- Entire substitution into a word, with both first projections retained. -/
theorem word_substitute (n : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ power G (n+1)) :
    p ≫ word G (n+1) = ⁅p ≫ fst _ _,p ≫ snd _ _ ≫ fst _ _⁆ *
      (p ≫ snd _ _ ≫ snd _ _ ≫ word G n) := by
  simp only [word,MonObj.comp_mul,GroupCommutatorFamily.precomp,Category.assoc]

theorem append_word {X : Over (NaiveOrthogonal.Base (A := k))}
    (n m : ℕ) (p : X ⟶ power G n) (q : X ⟶ power G m) :
    append G n m p q ≫ word G (m+n) = (p ≫ word G n) * (q ≫ word G m) := by
  induction n with
  | zero => simp only [append,Nat.add_zero,word,MonObj.comp_one,one_mul]
  | succ n ih =>
    change append G (n+1) m p q ≫ word G ((m+n)+1) = _
    rw [append,word_lift,ih,word_substitute G n p]
    exact (mul_assoc _ _ _).symm

/-- Append ONE last pair,retaining length n+1. -/
def appendLast {X : Over (NaiveOrthogonal.Base (A := k))} :
    (n : ℕ) → (X ⟶ power G n) → (X ⟶ G) → (X ⟶ G) → (X ⟶ power G (n+1))
  | 0,_,x,y => lift x (lift y (toUnit X))
  | n+1,p,x,y => lift (p ≫ fst _ _) (lift (p ≫ snd _ _ ≫ fst _ _)
      (appendLast n (p ≫ snd _ _ ≫ snd _ _) x y))

theorem appendLast_word {X : Over (NaiveOrthogonal.Base (A := k))}
    (n : ℕ) (p : X ⟶ power G n) (x y : X ⟶ G) :
    appendLast G n p x y ≫ word G (n+1) = (p ≫ word G n) * ⁅x,y⁆ := by
  induction n with
  | zero =>
    rw [appendLast,word_lift G 0 X x y (toUnit X)]
    simp only [word,MonObj.comp_one,mul_one,one_mul]
  | succ n ih =>
    rw [appendLast,word_lift,ih,word_substitute G n p]
    exact (mul_assoc _ _ _).symm

/-- Reverse the pairs and swap each pair, without point choices. -/
def reverse {X : Over (NaiveOrthogonal.Base (A := k))} :
    (n : ℕ) → (X ⟶ power G n) → (X ⟶ power G n)
  | 0,_ => toUnit X
  | n+1,p => appendLast G n (reverse n (p ≫ snd _ _ ≫ snd _ _))
      (p ≫ snd _ _ ≫ fst _ _) (p ≫ fst _ _)

theorem reverse_word {X : Over (NaiveOrthogonal.Base (A := k))}
    (n : ℕ) (p : X ⟶ power G n) :
    reverse G n p ≫ word G n = (p ≫ word G n)⁻¹ := by
  induction n with
  | zero => simp only [reverse,word,MonObj.comp_one,inv_one]
  | succ n ih =>
    rw [reverse,appendLast_word,ih,word_substitute G n p,mul_inv_rev]
    congr 1
    simp only [commutatorElement_def,mul_inv_rev,inv_inv]
    simp only [mul_assoc]

/-- Universal conjugation of every tuple coordinate. -/
def conjugate {X : Over (NaiveOrthogonal.Base (A := k))} (a : X ⟶ G) :
    (n : ℕ) → (X ⟶ power G n) → (X ⟶ power G n)
  | 0,_ => toUnit X
  | n+1,p => lift (a * (p ≫ fst _ _) * a⁻¹)
      (lift (a * (p ≫ snd _ _ ≫ fst _ _) * a⁻¹)
        (conjugate a n (p ≫ snd _ _ ≫ snd _ _)))

theorem conjugate_word {X : Over (NaiveOrthogonal.Base (A := k))}
    (a : X ⟶ G) (n : ℕ) (p : X ⟶ power G n) :
    conjugate G a n p ≫ word G n = a * (p ≫ word G n) * a⁻¹ := by
  induction n with
  | zero => simp only [conjugate,word,MonObj.comp_one,mul_one,mul_inv_cancel]
  | succ n ih =>
    rw [conjugate,word_lift,ih,word_substitute G n p]
    simp [commutatorElement_def,mul_assoc]
end LocalDensityMass.CommutatorWords
