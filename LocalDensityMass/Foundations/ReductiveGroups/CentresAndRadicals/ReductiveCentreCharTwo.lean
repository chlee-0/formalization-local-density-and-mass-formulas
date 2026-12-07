import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ReductiveBorelIntersectionTorus
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveAscent
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.GeometricRadicalClause

/-! The characteristic-two reduction of the multiplicative-type criterion for the center to the whole centralizer theorem. -/

open TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

/-- After extending a characteristic-two field, the same reductive Hopf algebra
meets the hypotheses of the whole-ideal centralizer theorem. -/
theorem hopfReductiveSelfCentralizing_of_maximalTorusCentralizer_charTwo
    (κ : Type u) [Field κ] [CharP κ 2]
    (hB : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
      (H : FiniteTypeCommHopfAlgCat.{u, u} K),
      reductiveCommHopfAlgProperty K H → MaximalTorusSelfCentralizing K H) :
    HopfReductiveSelfCentralizing κ := by
  intro H hH K _ _ _
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  exact hB K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
    (ReductiveAscent.reductive_baseChange H hH K)

/-- The multiplicative-type criterion for the center in characteristic two, under the explicit
whole-ideal form of Milne 17.61(a) in characteristic two. -/
theorem centreCriterion_of_maximalTorusCentralizer_charTwo
    (κ : Type u) [Field κ] [CharP κ 2]
    (hB : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
      (H : FiniteTypeCommHopfAlgCat.{u, u} K),
      reductiveCommHopfAlgProperty K H → MaximalTorusSelfCentralizing K H) :
    ClassicalCriteria.ReductiveCentre.Criterion κ :=
  centreCriterion_of_hopfReductiveSelfCentralizing_alone
    (hopfReductiveSelfCentralizing_of_maximalTorusCentralizer_charTwo κ hB)

/-- The multiplicative-type criterion for the center over the characteristic-two field. -/
theorem centreCriterion_charTwo (κ : Type u) [Field κ] [CharP κ 2] :
    ClassicalCriteria.ReductiveCentre.Criterion κ :=
  centreCriterion_of_maximalTorusCentralizer_charTwo κ
    (fun K _ _ _ G hG =>
      Milne1761.ReductiveBorelIntersectionTorus.maximalTorusSelfCentralizing_charTwo K G hG)

end LocalDensityMass.Foundations.ReductiveGroups
