import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.NormalizerWeightProjection

/-! # Nonvanishing of the transported weight covector

When the selected nonzero component spans a normalizer translate of the
reference line, orthogonality identifies its weight. The selecting covector
transported by the inverse normalizer then detects the vector.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TransportedWeightCovector

/-- A nonzero projected line determines its transported weight and is detected
by the inverse translate of the reference covector. -/
theorem transported_covector_ne_zero_of_span_eq
    {k G X V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : G →* Module.End k V) (p : X → Module.End k V) (g : G) (w : X → X)
    {i j : X} {m v : V} (η : Module.Dual k V)
    (htransport : (p (w i)).comp (ρ g) = (ρ g).comp (p i))
    (horthogonal : ∀ {a b : X}, a ≠ b → p a (p b v) = 0)
    (hm : p i m = m) (hη : η m ≠ 0) (hv : p j v ≠ 0)
    (hline : k ∙ p j v = k ∙ ρ g m) :
    w i = j ∧ ((η.comp (p i)).comp (ρ g⁻¹)) v ≠ 0 := by
  have hmem : p j v ∈ k ∙ ρ g m := by
    rw [← hline]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    exact hv hc.symm
  have hcomm (x : V) : p (w i) (ρ g x) = ρ g (p i x) :=
    DFunLike.congr_fun htransport x
  have hfix : p (w i) (p j v) = p j v := by
    calc
      _ = p (w i) (c • ρ g m) := congrArg (p (w i)) hc.symm
      _ = c • ρ g m := by rw [map_smul, hcomm, hm]
      _ = _ := hc
  have hweight : w i = j := by
    by_contra h
    exact hv (hfix.symm.trans (horthogonal h))
  have hleft (x : V) : ρ g⁻¹ (ρ g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hright (x : V) : ρ g (ρ g⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hcoord : p i (ρ g⁻¹ v) = c • m := by
    calc
      _ = ρ g⁻¹ (ρ g (p i (ρ g⁻¹ v))) := (hleft _).symm
      _ = ρ g⁻¹ (p j v) := by rw [← hcomm, hright, hweight]
      _ = _ := by rw [← hc, map_smul, hleft]
  refine ⟨hweight, ?_⟩
  change η (p i (ρ g⁻¹ v)) ≠ 0
  rw [hcoord, map_smul, smul_eq_mul]
  exact mul_ne_zero hc0 hη

open TauCeti ExtremalWeightComponents NormalizerWeightProjection

/-- The translated covector is nonzero on the whole test vector once the
line of a nonzero component is identified with the translated reference line. -/
theorem normalizer_covector_ne_zero_of_span_eq {k H X V : Type*}
    [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup X]
    [AddCommGroup V] [Module k V] [Comodule k H V]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (g : BialgHom.normalizerPoints π hπ) {i j : X} {m v : V}
    (η : Module.Dual k V) (hm : m ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom i)
    (hη : η m ≠ 0) (hv : projection π.toCoalgHom j v ≠ 0)
    (hline : k ∙ projection π.toCoalgHom j v =
      k ∙ Comodule.basePointsRepresentation (H := H) V g.val m) :
    BialgHom.normalizerCharacterHom π hπ g i = j ∧
      ((η.comp (projection π.toCoalgHom i)).comp
        (Comodule.basePointsRepresentation (H := H) V (g.val)⁻¹)) v ≠ 0 := by
  letI : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict (M := V) π.toCoalgHom
  let ρ := (Comodule.basePointsRepresentation (H := H) V).comp
    (BialgHom.normalizerPoints π hπ).subtype
  exact transported_covector_ne_zero_of_span_eq ρ (projection π.toCoalgHom) g
    (BialgHom.normalizerCharacterHom π hπ g) η (projection_comp_normalizer π hπ g i)
    (fun hne ↦ Comodule.weightProj_weightProj_of_ne hne v) (Comodule.weightProj_of_mem hm)
    hη hv hline

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TransportedWeightCovector
