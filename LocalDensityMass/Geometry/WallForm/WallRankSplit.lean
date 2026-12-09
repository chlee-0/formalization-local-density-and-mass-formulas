import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian

/-! Split-kernel decomposition behind Wall rank decrease.
The splitting/ker-inclusion hypotheses are explicit here and constructed
from the block matrices in the source application. -/
noncomputable section
namespace LocalDensityMass.WallRankSplit
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {J : Type w} [AddCommGroup J] [Module K J]

/-- Whole extracted map, in noncommutative order. -/
def extracted (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J) : V →ₗ[K] V := (D.comp w).comp Y

/-- Whole remaining image map. -/
def remainder (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J) : V →ₗ[K] V := D-extracted D w Y

/-- Splitting keeps the coordinate. -/
theorem split_apply (w : J →ₗ[K] V) (Y : V →ₗ[K] J) (hs : Y.comp w=LinearMap.id) (t : J) :
    Y (w t)=t := congrArg (fun f : J →ₗ[K] J => f t) hs

/-- The extracted image embedding is injective because ker(D) is
annihilated by the coordinate map Y. -/
theorem image_injective (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J)
    (hs : Y.comp w=LinearMap.id) (hk : LinearMap.ker D ≤ LinearMap.ker Y) :
    Function.Injective (D.comp w) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro t ht
  change t=0
  have hy : Y (w t)=0 := hk (show w t ∈ LinearMap.ker D from ht)
  rw [split_apply w Y hs] at hy
  exact hy

/-- Entire kernel of the remaining map is the kernel times block coordinates, with explicit inverse x ↦ (x-wYx,Yx). -/
def kernelEquiv (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J)
    (hs : Y.comp w=LinearMap.id) (hk : LinearMap.ker D ≤ LinearMap.ker Y) :
    LinearMap.ker (remainder D w Y) ≃ₗ[K] (LinearMap.ker D × J) where
  toFun x := (⟨x.val-w (Y x.val), by
    have hx : D x.val-D (w (Y x.val))=0 := x.property
    change D (x.val-w (Y x.val))=0
    rw [map_sub]
    exact hx⟩, Y x.val)
  invFun p := ⟨p.1.val+w p.2, by
    change D (p.1.val+w p.2)-D (w (Y (p.1.val+w p.2)))=0
    have hy : Y p.1.val=0 := hk p.1.property
    have ht : Y (p.1.val+w p.2)=p.2 := by rw [map_add, hy, split_apply w Y hs, zero_add]
    have hd : D p.1.val=0 := p.1.property
    rw [ht, map_add, hd, zero_add, sub_self]⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val-w (Y x.val))+w (Y x.val)=x.val
    abel
  right_inv p := by
    have hy : Y p.1.val=0 := hk p.1.property
    have ht : Y (p.1.val+w p.2)=p.2 := by
      rw [map_add, hy, split_apply w Y hs, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (p.1.val+w p.2)-w (Y (p.1.val+w p.2))=p.1.val
      rw [ht]
      abel
    · exact ht
  map_add' x z := by
    apply Prod.ext
    · apply Subtype.ext
      change (x.val+z.val)-w (Y (x.val+z.val))=(x.val-w (Y x.val))+(z.val-w (Y z.val))
      simp only [map_add]
      abel
    · exact Y.map_add x.val z.val
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x.val-w (Y (c • x.val))=c • (x.val-w (Y x.val))
      rw [map_smul, map_smul, smul_sub]
    · exact Y.map_smul c x.val

/-- The same extracted range has exact block dimension, including zero J. -/
theorem extracted_finrank (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J)
    (hs : Y.comp w=LinearMap.id) (hk : LinearMap.ker D ≤ LinearMap.ker Y) :
    Module.finrank K (LinearMap.range (extracted D w Y))=Module.finrank K J := by
  have hy : Function.Surjective Y := fun t => ⟨w t, split_apply w Y hs t⟩
  rw [extracted, LinearMap.range_comp_of_range_eq_top (D.comp w) (LinearMap.range_eq_top.mpr hy)]
  exact LinearMap.finrank_range_of_inj (image_injective D w Y hs hk)

variable [FiniteDimensional K V] [FiniteDimensional K J]

/-- Exact additive rank balance, before any natural subtraction. -/
theorem remainder_finrank_balance (D : V →ₗ[K] V) (w : J →ₗ[K] V) (Y : V →ₗ[K] J)
    (hs : Y.comp w=LinearMap.id) (hk : LinearMap.ker D ≤ LinearMap.ker Y) :
    Module.finrank K (LinearMap.range (remainder D w Y))+Module.finrank K J=
      Module.finrank K (LinearMap.range D) := by
  have he := (kernelEquiv D w Y hs hk).finrank_eq
  rw [Module.finrank_prod] at he
  have hd := D.finrank_range_add_finrank_ker
  have hr := (remainder D w Y).finrank_range_add_finrank_ker
  omega
end LocalDensityMass.WallRankSplit
