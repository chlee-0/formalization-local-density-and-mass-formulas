import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveProjectiveClass

/-! Coordinate ratios on unit charts over arbitrary rings.
These are affine chart data, not a Proj morphism or projective quotient. -/
noncomputable section
open scoped Matrix
universe u
namespace LocalDensityMass.PrimitiveProjectiveChart
open PrimitiveProjective
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}

def inverse (a : R) (ha : IsUnit a) : R := (isUnit_iff_exists_inv.mp ha).choose

theorem mul_inverse (a : R) (ha : IsUnit a) : a * inverse a ha = 1 :=
  (isUnit_iff_exists_inv.mp ha).choose_spec

/-- An coordinate ratio with internally chosen inverse. -/
def ratios (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) : Fin n → R :=
  fun j => v j * inverse (v i) hi

theorem ratios_self (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    ratios v i hi i = 1 := mul_inverse _ _

/-- Whole vector reconstruction on its coordinate chart. -/
theorem reconstruct (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    v = v i • ratios v i hi := by
  funext j
  change v j = v i * (v j * inverse (v i) hi)
  rw [mul_left_comm,mul_inverse,mul_one]

/-- The normalized chart vector is primitive by its coordinate1. -/
theorem ratios_primitive (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    Primitive (ratios v i hi) := by
  classical
  refine ⟨Pi.single i 1,?_⟩
  simp [dotProduct,Pi.single_apply,ratios_self]

/-- Normalization retains the same primitive unit class. -/
theorem point_ratios (v : Fin n → R) (hv : Primitive v) (i : Fin n) (hi : IsUnit (v i)) :
    point v hv = point (ratios v i hi) (ratios_primitive v i hi) := by
  apply (point_eq_iff_scalar _ _).mpr
  exact ⟨v i,reconstruct v i hi⟩

/-- Every scalar map retains the chosen inverse, by inverse uniqueness. -/
theorem inverse_map (f : R →+* S) (a : R) (ha : IsUnit a) :
    inverse (f a) (ha.map f) = f (inverse a ha) := by
  have he : f a * f (inverse a ha) = 1 := by rw [← map_mul,mul_inverse,map_one]
  calc
    _ = inverse (f a) (ha.map f) * (f a * f (inverse a ha)) := by rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,mul_comm (inverse _ _),mul_inverse,one_mul]

/-- Whole chart coordinates are natural,including zero/nonreduced receivers. -/
theorem ratios_map (f : R →+* S) (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    ratios (f ∘ v) i (hi.map f) = f ∘ ratios v i hi := by
  funext j
  change f (v j) * inverse (f (v i)) (hi.map f) = f (v j * inverse (v i) hi)
  rw [inverse_map,map_mul]

/-- Both unit coordinates give the exact whole overlap equation. -/
theorem overlap (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) :
    ratios v i hi = ratios v i hi j • ratios v j hj := by
  funext l
  change v l * inverse (v i) hi = (v j * inverse (v i) hi) * (v l * inverse (v j) hj)
  calc
    _ = (v j * inverse (v j) hj) * (v l * inverse (v i) hi) := by rw [mul_inverse,one_mul]
    _ = _ := by ring

/-- The transition coefficient on the overlap is an unit. -/
theorem overlap_isUnit (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) :
    IsUnit (ratios v i hi j) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨ratios v j hj i,?_⟩
  change (v j * inverse (v i) hi) * (v i * inverse (v j) hj) = 1
  calc
    _ = (v i * inverse (v i) hi) * (v j * inverse (v j) hj) := by ring
    _ = 1 := by rw [mul_inverse,mul_inverse,one_mul]

/-- Ratios exactly detect primitive-class equality on a common unit chart. -/
theorem ratios_eq_iff_point_eq (v w : Fin n → R) (hv : Primitive v) (hw : Primitive w)
    (i : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (w i)) :
    ratios v i hi = ratios w i hj ↔ point v hv = point w hw := by
  constructor
  · intro h
    rw [point_ratios v hv i hi,point_ratios w hw i hj]
    exact congrArg (fun x => Quotient.mk (vectorSetoid R n) x)
      (Subtype.ext h)
  · intro h
    obtain ⟨c,hc⟩ := (point_eq_iff _ _).mp h
    have hcI : v i = (c : R) * w i := congrFun hc i
    have he : inverse (v i) hi * (c : R) = inverse (w i) hj := by
      have h1 : (w i) * (inverse (v i) hi * (c : R)) = 1 := by
        calc
          _ = ((c : R) * w i) * inverse (v i) hi := by ring
          _ = v i * inverse (v i) hi := congrArg (fun z => z * inverse (v i) hi) hcI.symm
          _ = 1 := mul_inverse _ _
      calc
        _ = (inverse (v i) hi * (c : R)) * (w i * inverse (w i) hj) := by rw [mul_inverse,mul_one]
        _ = (w i * (inverse (v i) hi * (c : R))) * inverse (w i) hj := by ring
        _ = _ := by rw [h1,one_mul]
    funext l
    change v l * inverse (v i) hi = w l * inverse (w i) hj
    rw [show v l = (c : R) * w l from congrFun hc l]
    calc
      _ = w l * (inverse (v i) hi * (c : R)) := by ring
      _ = _ := by rw [he]
end LocalDensityMass.PrimitiveProjectiveChart
