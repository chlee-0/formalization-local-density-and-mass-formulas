import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelNormalizerFamily
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.LineStabilizerWeight
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual

/-! Whole stabilizer transport and the centralizer weights of the translated chart forms. -/

noncomputable section

open CategoryTheory TauCeti TauCeti.Comodule TauCeti.HopfIdeal WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NormalizerDualLineWeight

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M]

local notation "P" => WithConv (G →ₐ[k] k)
local notation "ρ" => basePointsRepresentation (R := k) (H := G) M

private theorem mapValue_ofId_self (g : P) :
    AlgHom.mapValue (H := G) (Algebra.ofId k (CommAlgCat.of k k)) g = g := by
  apply ofConv_injective
  rw [AlgHom.mapValue_apply, ofConv_toConv]
  exact AlgHom.ext fun _ ↦ rfl

/-- A Borel in the whole stabilizer of a line conjugates into the whole
stabilizer of the translated line. The conjugate Borel detects the inclusion. -/
theorem stabilizerHopfIdeal_span_action_le_conjugate_borel (m : M) (g : P)
    (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B)
    (hD : (k ∙ m).stabilizerHopfIdeal G ≤ B) :
    (k ∙ ρ g m).stabilizerHopfIdeal G ≤ B.conjugate g := by
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G (B.conjugate g)) :=
    (smoothCommHopfAlgProperty_iff _).mp
      ((isBorelOverAlgClosed_iff _ _ _).mp (hB.conjugate g)).2.prop.smooth
  let _ : IsReduced (FiniteTypeCommHopfAlgCat.quotient G (B.conjugate g)) :=
    isReduced_of_smooth k _
  apply HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) (H := G.obj)
  intro t ht
  have hc := CommHopfAlgCat.pointConjugation_mem_conjugate_iff B g (CommAlgCat.of k k)
    (g⁻¹ * t * g)
  rw [mapValue_ofId_self G, show g * (g⁻¹ * t * g) * g⁻¹ = t by simp [mul_assoc]] at hc
  have hst := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj hD
    (CommAlgCat.of k k) (hc.mp ht)
  have h := (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff G (k ∙ m)
    (g⁻¹ * t * g)).mp hst
  apply (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff G (k ∙ ρ g m) t).mpr
  have hspan : (k ∙ m).map (ρ g) = k ∙ ρ g m := by
    rw [Submodule.map_span, Set.image_singleton]
  have hcomp : (ρ g).comp (ρ (g⁻¹ * t * g)) = (ρ t).comp (ρ g) := by
    change ρ g * ρ (g⁻¹ * t * g) = ρ t * ρ g
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]
  rw [← hspan, ← Submodule.map_comp, ← hcomp, Submodule.map_comp, h]

variable [Module.Finite k M]

attribute [local instance] TauCeti.Comodule.dual

local notation "ρdual" => basePointsRepresentation (R := k) (H := G) (Module.Dual k M)

/-- The dual point action pulls back the form by the inverse point. -/
theorem dual_action_eq_comp_inv (ψ : Module.Dual k M) (g : P) :
    ρdual g ψ = ψ.comp (ρ g⁻¹) := by
  apply LinearMap.ext
  intro v
  have h := apply_matrixCoefficient g (Module.Dual.eval k M v) ψ
  rw [matrixCoefficient_dual_eval] at h
  have hinv (z : G) : (g⁻¹).ofConv z = g.ofConv (HopfAlgebra.antipode k z) := by
    rw [WithConv.algHom_inv_def, WithConv.ofConv_toConv, AlgHom.antipodeComp_apply]
  rw [← hinv, apply_matrixCoefficient] at h
  exact h.symm

/-- Each inverse-pullback chart form has a unique weight for the whole
maximal-torus centralizer in characteristic two. -/
theorem existsUnique_normalizer_centralizer_dual_weight [CharP k 2] [Algebra.Smooth k G]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hT : IsMaximalTorus k G.obj (HopfIdeal.kerOfSurjective π hπ))
    (B : HopfIdeal k G) (hB : B ∈ BorelNormalizerFamily.borelsContaining G
      (HopfIdeal.kerOfSurjective π hπ))
    (ψ : Module.Dual k M) (hψ : ψ ≠ 0) (hD : (k ∙ ψ).stabilizerHopfIdeal G ≤ B)
    (n : BialgHom.normalizerPoints π hπ) :
    let J := BialgHom.centralizerHopfIdeal π
    let φ := ψ.comp (ρ n.val⁻¹)
    (k ∙ φ).stabilizerHopfIdeal G ≤ J ∧
      ∃! χ : GroupLike k (G ⧸ J.toIdeal), φ ∈ J.weightSpace (Module.Dual k M) χ := by
  dsimp only
  rw [← dual_action_eq_comp_inv G ψ n.val]
  have hBn := (BorelNormalizerFamily.conjugate_mem_borelsContaining_iff G π hπ n B).mpr hB
  have hsub := (stabilizerHopfIdeal_span_action_le_conjugate_borel G ψ n.val B hB.1 hD).trans
    (NilpotentBorelSolvability.centralizer_le_of_isBorel G π hπ hG hT hBn.1 hBn.2)
  have hne : ρdual n.val ψ ≠ 0 := by
    intro h
    have hz := congrArg (ρdual n.val⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at hz
    exact hψ hz
  exact ⟨hsub, LineStabilizerWeight.existsUnique_dual_weight_of_stabilizer_le _ _ hne hsub⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NormalizerDualLineWeight
