import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleEvaluation
import LocalDensityMass.Foundations.Unipotence.WittTwoPoints

/-! The polynomial cocycle group on arbitrary receiving algebras. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleExtension
open PolynomialCocycleHalving
universe u v
variable {k : Type u} [CommRing k]
@[ext] structure Point (f : PairRing (R := k)) (T : Type v) where
  first : T
  second : T
namespace Point
variable (f : PairRing (R := k)) {T : Type v} [CommRing T] [Algebra k T]
instance : One (Point f T) := ⟨⟨0,0⟩⟩
instance : Mul (Point f T) := ⟨fun p q => ⟨p.first+q.first,p.second+q.second-pairValue f p.first q.first⟩⟩
instance : Inv (Point f T) := ⟨fun p => ⟨-p.first,-p.second+pairValue f (-p.first) p.first⟩⟩

def group (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0) :
    CommGroup (Point f T) where
  mul_assoc p q r := by
    ext
    · change (p.first+q.first)+r.first=p.first+(q.first+r.first)
      ring
    · change (p.second+q.second-pairValue f p.first q.first)+r.second-pairValue f (p.first+q.first) r.first =
        p.second+(q.second+r.second-pairValue f q.first r.first)-pairValue f p.first (q.first+r.first)
      linear_combination pairValue_cocycle f hc p.first q.first r.first
  one_mul p := by
    ext
    · change 0+p.first=p.first
      ring
    · change 0+p.second-pairValue f 0 p.first=p.second
      rw [pairValue_left f hl]
      ring
  mul_one p := by
    ext
    · change p.first+0=p.first
      ring
    · change p.second+0-pairValue f p.first 0=p.second
      rw [pairValue_right f hr]
      ring
  inv_mul_cancel p := by
    ext
    · change -p.first+p.first=0
      ring
    · change (-p.second+pairValue f (-p.first) p.first)+p.second-pairValue f (-p.first) p.first=0
      ring
  mul_comm p q := by
    ext
    · change p.first+q.first=q.first+p.first
      ring
    · change p.second+q.second-pairValue f p.first q.first = q.second+p.second-pairValue f q.first p.first
      rw [pairValue_swap f hs p.first q.first]
      ring
end Point
end LocalDensityMass.PolynomialCocycleExtension
