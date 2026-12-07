import LocalDensityMass.Geometry.Kernel.SchemeKernel.CommutativePowerKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Foundations.GroupCentres.ZeroCenterCommutator
import Mathlib.RingTheory.KrullDimension.Field

/-! A zero-dimensional whole square kernel makes a connected reduced group
with a finite two-power exponent trivial,over the base field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.PowerKernelPositiveDimension
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsCommMonObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsReduced G.left] [ConnectedSpace G.left]
local instance positivePowerHom : IsMonHom (CommutativePowerKernel.power G 2) :=
  CommutativePowerKernel.power_isMonHom G 2
local instance positiveKernelGroup : GrpObj (CommutativePowerKernel.object G 2) :=
  CommutativePowerKernel.groupObject G 2
local instance positiveKernelAffine : IsAffine (CommutativePowerKernel.object G 2).left :=
  (CommutativePowerKernel.geometry G 2).1
local instance positiveKernelFinite : LocallyOfFiniteType (CommutativePowerKernel.object G 2).hom :=
  (CommutativePowerKernel.geometry G 2).2
local instance positiveKernelInclusionHom : IsMonHom (CommutativePowerKernel.inclusion G 2) :=
  CommutativePowerKernel.inclusion_isMonHom G 2

/-- The preceding power lifts into the whole kernel. Its group unit
anchors constancy;neither kernel reducedness nor geometric-point detection is used. -/
theorem halve_trivial_power (hd : topologicalKrullDim (CommutativePowerKernel.object G 2).left = 0)
    (n : ℕ) (hn : (𝟙 G)^(2^(n+1)) = 1) : (𝟙 G)^(2^n) = 1 := by
  let f := CommutativePowerKernel.power G (2^n)
  letI : IsMonHom f := CommutativePowerKernel.power_isMonHom G (2^n)
  have hf : f ≫ CommutativePowerKernel.power G 2 = 1 := by
    change ((𝟙 G)^(2^n)) ≫ ((𝟙 G)^2) = 1
    rw [MonObj.comp_pow,Category.comp_id,← pow_mul,← Nat.pow_succ]
    exact hn
  let q : G ⟶ CommutativePowerKernel.object G 2 :=
    GroupSchemeKernel.lift (CommutativePowerKernel.power G 2) f hf
  letI : IsMonHom q := GroupSchemeKernel.lift_isMonHom _ f hf
  have hq : q = 1 := ZeroCenterCommutator.unit_anchored_eq_one G
    (CommutativePowerKernel.object G 2) hd q (IsMonHom.one_hom q)
  have he : q ≫ CommutativePowerKernel.inclusion G 2 = f :=
    GroupSchemeKernel.lift_inclusion _ f hf
  rw [hq,MonObj.one_comp] at he
  exact he.symm

/-- Descending the finite power bound gives entire identity=unit. -/
theorem identity_eq_one (hd : topologicalKrullDim (CommutativePowerKernel.object G 2).left = 0)
    (hbound : ∃ N : ℕ, (𝟙 G)^(2^N) = 1) : (𝟙 G : G ⟶ G) = 1 := by
  have h : ∀ r : ℕ, (𝟙 G)^(2^r) = 1 → (𝟙 G : G ⟶ G) = 1 := by
    intro r
    induction r with
    | zero =>
      intro hr
      simpa only [pow_zero,pow_one] using hr
    | succ r ih =>
      intro hr
      exact ih (halve_trivial_power G hd r hr)
  obtain ⟨N,hN⟩ := hbound
  exact h N hN

/-- Both unit/structure inverses turn whole identity=unit into dimension zero. -/
theorem dimension_zero_of_identity (h : (𝟙 G : G ⟶ G) = 1) :
    topologicalKrullDim G.left = 0 := by
  let e : G ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) :=
    { hom := toUnit G
      inv := η[G]
      hom_inv_id := h.symm
      inv_hom_id := Subsingleton.elim _ _ }
  let e' : G.left ≅ NaiveOrthogonal.Base (A := k) := (Over.forget _).mapIso e
  have he := e'.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e'.hom
  exact he.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans
    (ringKrullDim_eq_zero_of_field k))

theorem dimension_zero (hd : topologicalKrullDim (CommutativePowerKernel.object G 2).left = 0)
    (hbound : ∃ N : ℕ, (𝟙 G)^(2^N) = 1) : topologicalKrullDim G.left = 0 :=
  dimension_zero_of_identity G (identity_eq_one G hd hbound)

/-- Counit supplies nonnegative kernel dimension. Strict source positivity
and a finite power bound force STRICT whole-kernel positivity. -/
theorem positive (hG : 0 < topologicalKrullDim G.left)
    (hbound : ∃ N : ℕ, (𝟙 G)^(2^N) = 1) :
    0 < topologicalKrullDim (CommutativePowerKernel.object G 2).left := by
  let R : Type u := NaiveOrthogonal.globalRing (CommutativePowerKernel.object G 2)
  let ε := GroupGammaUnitFibre.counit (CommutativePowerKernel.object G 2)
  letI : Nontrivial R := ε.toRingHom.domain_nontrivial
  have he := (CommutativePowerKernel.object G 2).left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    (CommutativePowerKernel.object G 2).left.isoSpec.hom
  have h0 : 0 ≤ topologicalKrullDim (CommutativePowerKernel.object G 2).left := by
    rw [he]
    change 0 ≤ topologicalKrullDim (PrimeSpectrum R)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_nonneg_of_nontrivial
  by_contra h
  have hd := le_antisymm (le_of_not_gt h) h0
  exact (ne_of_gt hG) (dimension_zero G hd hbound)

end LocalDensityMass.PowerKernelPositiveDimension
