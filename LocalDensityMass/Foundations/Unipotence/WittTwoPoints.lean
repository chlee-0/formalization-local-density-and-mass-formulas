import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-! The literal two-coordinate integral 2-typical Witt additive law.
Ghost normalization is retained before specialization to characteristic two. -/
noncomputable section
namespace LocalDensityMass.WittTwo
universe u
@[ext] structure Point (T : Type u) where
  first : T
  second : T
namespace Point
variable {T : Type u} [CommRing T]
instance : One (Point T) := ⟨⟨0,0⟩⟩
instance : Mul (Point T) := ⟨fun p q =>
  ⟨p.first+q.first,p.second+q.second-p.first*q.first⟩⟩
instance : Inv (Point T) := ⟨fun p => ⟨-p.first,-p.second-p.first^2⟩⟩
instance : CommGroup (Point T) where
  mul_assoc p q r := by
    apply Point.ext
    · change (p.first+q.first)+r.first=p.first+(q.first+r.first)
      ring
    · change (p.second+q.second-p.first*q.first)+r.second-(p.first+q.first)*r.first =
        p.second+(q.second+r.second-q.first*r.first)-p.first*(q.first+r.first)
      ring
  one_mul p := by
    apply Point.ext
    · change 0+p.first=p.first
      ring
    · change 0+p.second-0*p.first=p.second
      ring
  mul_one p := by
    apply Point.ext
    · change p.first+0=p.first
      ring
    · change p.second+0-p.first*0=p.second
      ring
  inv_mul_cancel p := by
    apply Point.ext
    · change -p.first+p.first=0
      ring
    · change (-p.second-p.first^2)+p.second-(-p.first)*p.first=0
      ring
  mul_comm p q := by
    apply Point.ext
    · change p.first+q.first=q.first+p.first
      ring
    · change p.second+q.second-p.first*q.first=q.second+p.second-q.first*p.first
      ring
@[simp] theorem first_one : (1 : Point T).first = 0 := rfl
@[simp] theorem second_one : (1 : Point T).second = 0 := rfl
@[simp] theorem first_mul (p q : Point T) : (p*q).first = p.first+q.first := rfl
@[simp] theorem second_mul (p q : Point T) :
    (p*q).second = p.second+q.second-p.first*q.first := rfl

/-- Integral Witt ghost-coordinate normalization;no division in receiving rings. -/
theorem ghost_mul (p q : Point T) :
    (p*q).first^2 + 2*(p*q).second =
      (p.first^2+2*p.second)+(q.first^2+2*q.second) := by
  simp only [first_mul,second_mul]
  ring

theorem cocycle_normalization (x y : T) : x^2+y^2-(x+y)^2 = 2*(-x*y) := by ring

theorem square (p : Point T) (h2 : (2 : T) = 0) :
    p^2 = ⟨0,p.first^2⟩ := by
  have hn (x : T) : -x = x := by
    apply (neg_eq_iff_add_eq_zero).mpr
    rw [← two_mul,h2,zero_mul]
  rw [pow_two]
  ext
  · change p.first+p.first=0
    rw [← two_mul,h2,zero_mul]
  · change p.second+p.second-p.first*p.first=p.first^2
    rw [← two_mul,h2,zero_mul,zero_sub,hn,pow_two]

def map {S : Type u} [CommRing S] (f : T →+* S) : Point T →* Point S where
  toFun p := ⟨f p.first,f p.second⟩
  map_one' := by ext <;> exact map_zero f
  map_mul' p q := by
    apply Point.ext
    · change f (p.first+q.first)=f p.first+f q.first
      exact map_add f _ _
    · change f (p.second+q.second-p.first*q.first)=
        f p.second+f q.second-f p.first*f q.first
      simp only [map_add,map_sub,map_mul]
end Point
end LocalDensityMass.WittTwo
