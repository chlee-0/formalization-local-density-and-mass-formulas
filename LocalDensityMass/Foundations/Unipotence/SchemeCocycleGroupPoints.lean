import LocalDensityMass.Foundations.Unipotence.SchemeAdditiveCocycle
import LocalDensityMass.Foundations.Unipotence.GaGraphPushout

/-! The twisted all-scheme point GROUP constructed from a whole cocycle.
The second-coordinate law is positive: a*b*c(h,h'). -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SchemeCocycleGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance pointsGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownGaComm : IsCommMonObj (AdditiveGroupScheme.object k) := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  exact ⟨⟨GaGraphPushout.point_comm X⟩⟩
variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k)

@[ext] structure Point (c : H ⊗ H ⟶ AdditiveGroupScheme.object k) (X : Over (NaiveOrthogonal.Base (A := k))) where
  first : X ⟶ H
  second : X ⟶ AdditiveGroupScheme.object k

namespace Point
variable {c} {X : Over (NaiveOrthogonal.Base (A := k))}
instance : One (Point c X) := ⟨⟨1,1⟩⟩
instance : Mul (Point c X) := ⟨fun p q => ⟨p.first*q.first,
  p.second*q.second*SchemeAdditiveCocycle.value c p.first q.first⟩⟩
instance : Inv (Point c X) := ⟨fun p => ⟨p.first⁻¹,
  p.second⁻¹*(SchemeAdditiveCocycle.value c p.first⁻¹ p.first)⁻¹⟩⟩

variable (c) [IsCommMonObj H] (hc : SchemeAdditiveCocycle.Normalized c)
/-- All laws follow from the entire normalized symmetric cocycle equations. -/
def group : CommGroup (Point c X) where
  mul_assoc p q r := by
    apply Point.ext
    · exact mul_assoc _ _ _
    · change (p.second*q.second*SchemeAdditiveCocycle.value c p.first q.first)*r.second*
        SchemeAdditiveCocycle.value c (p.first*q.first) r.first =
        p.second*(q.second*r.second*SchemeAdditiveCocycle.value c q.first r.first)*
          SchemeAdditiveCocycle.value c p.first (q.first*r.first)
      calc
        _ = (p.second*q.second*r.second)*(SchemeAdditiveCocycle.value c p.first q.first*
            SchemeAdditiveCocycle.value c (p.first*q.first) r.first) := by ac_rfl
        _ = (p.second*q.second*r.second)*(SchemeAdditiveCocycle.value c q.first r.first*
            SchemeAdditiveCocycle.value c p.first (q.first*r.first)) := by rw [hc.cocycle]
        _ = _ := by ac_rfl
  one_mul p := by
    apply Point.ext
    · exact one_mul _
    · change 1*p.second*SchemeAdditiveCocycle.value c 1 p.first = p.second
      rw [hc.one_left,one_mul,mul_one]
  mul_one p := by
    apply Point.ext
    · exact mul_one _
    · change p.second*1*SchemeAdditiveCocycle.value c p.first 1 = p.second
      rw [hc.one_right,mul_one,mul_one]
  inv_mul_cancel p := by
    apply Point.ext
    · exact inv_mul_cancel _
    · change (p.second⁻¹*(SchemeAdditiveCocycle.value c p.first⁻¹ p.first)⁻¹)*p.second*
        SchemeAdditiveCocycle.value c p.first⁻¹ p.first = 1
      calc
        _ = (p.second⁻¹*p.second)*((SchemeAdditiveCocycle.value c p.first⁻¹ p.first)⁻¹*
          SchemeAdditiveCocycle.value c p.first⁻¹ p.first) := by ac_rfl
        _ = 1 := by rw [inv_mul_cancel,inv_mul_cancel,one_mul]
  mul_comm p q := by
    apply Point.ext
    · exact mul_comm _ _
    · change p.second*q.second*SchemeAdditiveCocycle.value c p.first q.first =
        q.second*p.second*SchemeAdditiveCocycle.value c q.first p.first
      rw [hc.symmetric,mul_comm p.second q.second]
end Point
end LocalDensityMass.SchemeCocycleGroup
