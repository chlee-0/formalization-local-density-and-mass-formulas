import LocalDensityMass.Foundations.Representations.RepresentationProjectiveCharts

/-! Whole quotient-chart overlap maps and inverse equations.
These affine chart transitions do not identify or glue Proj. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
variable {k : Type u} [Field k] {n : ℕ}

/-- The full quotient relation retains coordinate_i=1. -/
theorem coordinate_self (i : Fin n) : coordinate (k := k) i i = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (chartIdeal (k := k) i) (MvPolynomial.X i - 1) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The whole chart homomorphism is determined by its quotient coordinates. -/
theorem chartHom_ext {R : Type u} [CommRing R] [Algebra k R] (i : Fin n)
    (f g : chartRing (k := k) i →ₐ[k] R)
    (h : ∀ l,f (coordinate i l) = g (coordinate i l)) : f=g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- Pair-overlap ring. -/
abbrev overlapRing (i j : Fin n) := Localization.Away (coordinate (k := k) i j)

def overlapCoordinate (i j l : Fin n) : overlapRing (k := k) i j :=
  algebraMap (chartRing (k := k) i) _ (coordinate i l)

theorem overlapCoordinate_self (i j : Fin n) : overlapCoordinate (k := k) i j i = 1 := by
  rw [overlapCoordinate,coordinate_self,map_one]

theorem overlapCoordinate_unit (i j : Fin n) : IsUnit (overlapCoordinate (k := k) i j j) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- Normalization into the opposite whole quotient chart. -/
def transitionBase (i j : Fin n) : chartRing (k := k) j →ₐ[k] overlapRing (k := k) i j :=
  evaluate (overlapCoordinate i j) j (overlapCoordinate_unit i j)

theorem transitionBase_coordinate (i j l : Fin n) :
    transitionBase (k := k) i j (coordinate j l) =
      ratios (overlapCoordinate i j) j (overlapCoordinate_unit i j) l :=
  evaluate_coordinate _ _ _ _

/-- The reverse coordinate becomes an unit,including zero overlap rings. -/
theorem transitionBase_denominator_unit (i j : Fin n) :
    IsUnit (transitionBase (k := k) i j (coordinate j i)) := by
  rw [transitionBase_coordinate]
  apply overlap_isUnit
  rw [overlapCoordinate_self]
  exact isUnit_one

/-- The whole localization map. No transition/inverse certificate. -/
def transition (i j : Fin n) : overlapRing (k := k) j i →ₐ[k] overlapRing (k := k) i j :=
  IsLocalization.Away.liftAlgHom (coordinate j i) (f := transitionBase i j)
    (transitionBase_denominator_unit i j)

/-- Every quotient generator retains its normalized value. -/
theorem transition_coordinate (i j l : Fin n) :
    transition (k := k) i j (overlapCoordinate j i l) =
      ratios (overlapCoordinate i j) j (overlapCoordinate_unit i j) l := by
  change IsLocalization.Away.lift (coordinate (k := k) j i)
    (transitionBase_denominator_unit i j)
    (algebraMap (chartRing (k := k) j) (overlapRing (k := k) j i) (coordinate j l)) = _
  exact (IsLocalization.Away.lift_eq (coordinate (k := k) j i)
    (transitionBase_denominator_unit i j) (coordinate j l)).trans (transitionBase_coordinate i j l)

/-- Inverse uniqueness over arbitrary receivers. -/
theorem inverse_eq_of_mul {R : Type u} [CommRing R] (a b : R) (ha : IsUnit a)
    (h : a*b=1) : inverse a ha = b := by
  calc
    _ = inverse a ha * (a*b) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,mul_comm (inverse _ _),mul_inverse,one_mul]

/-- Renormalizing a normalized vector back at its coordinate recovers every entry. -/
theorem ratios_return {R : Type u} [CommRing R] (v : Fin n → R) (i j : Fin n)
    (hi : v i=1) (hj : IsUnit (v j))
    (hr : IsUnit (ratios v j hj i)) : ratios (ratios v j hj) i hr = v := by
  have he : ratios v j hj i * v j = 1 := by
    change (v i * inverse (v j) hj) * v j = 1
    rw [hi,one_mul,mul_comm,mul_inverse]
  have hinv := inverse_eq_of_mul _ _ hr he
  funext l
  change (v l * inverse (v j) hj) * inverse (ratios v j hj i) hr = v l
  rw [hinv]
  calc
    _ = v l * (v j * inverse (v j) hj) := by ring
    _ = _ := by rw [mul_inverse,mul_one]


/-- Equal whole vectors retain normalized ratios, with their unit proofs. -/
theorem ratios_congr {R : Type u} [CommRing R] {v w : Fin n → R}
    (h : v=w) (i : Fin n) (hi : IsUnit (v i)) (hw : IsUnit (w i)) :
    ratios v i hi = ratios w i hw := by
  subst w
  rfl

/-- Both overlap maps compose to the entire identity homomorphism. -/
theorem transition_comp (i j : Fin n) :
    (transition (k := k) i j).comp (transition j i) = AlgHom.id k (overlapRing (k := k) i j) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) i j))
  apply chartHom_ext (k := k) i
  intro l
  change transition (k := k) i j (transition (k := k) j i (overlapCoordinate (k := k) i j l)) =
    overlapCoordinate (k := k) i j l
  rw [transition_coordinate]
  have hn := ratios_map (transition (k := k) i j).toRingHom
    (overlapCoordinate j i) i (overlapCoordinate_unit j i)
  have hv : (transition (k := k) i j).toRingHom ∘ overlapCoordinate j i =
      ratios (overlapCoordinate i j) j (overlapCoordinate_unit i j) :=
    funext (transition_coordinate i j)
  have hr : IsUnit (ratios (overlapCoordinate (k := k) i j) j (overlapCoordinate_unit i j) i) := by
    rw [← transition_coordinate i j i]
    exact (overlapCoordinate_unit j i).map (transition (k := k) i j).toRingHom
  have hreturn := ratios_return (overlapCoordinate (k := k) i j) i j
    (overlapCoordinate_self i j) (overlapCoordinate_unit i j)
    hr
  exact (congrFun hn l).symm.trans
    ((congrFun (ratios_congr hv i _ hr) l).trans (congrFun hreturn l))

/-- Whole overlap algebra isomorphism with both inverse maps. -/
def overlapEquiv (i j : Fin n) : overlapRing (k := k) i j ≃ₐ[k] overlapRing (k := k) j i :=
  AlgEquiv.ofAlgHom (transition j i) (transition i j) (transition_comp j i) (transition_comp i j)
end LocalDensityMass.RepresentationProjectiveCharts
