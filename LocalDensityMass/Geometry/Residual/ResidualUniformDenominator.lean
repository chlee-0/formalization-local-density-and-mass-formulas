import LocalDensityMass.Foundations.AffineGeometry.Morphisms.LocalizedGenericEmbedding
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts

/-! Nonzero denominator for the same residual phi whole-preimage algebra.
Target/source basic opens and all section maps are retained. No Flat claim. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K]

/-- The public source constructs its chart, fraction field and ONE denominator;
whole generic kernel/open sections are controlled, without a certificate. -/
theorem residualProductField_uniformDenominator :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    let X := (T.obj (L.componentResidueObject D m)).left
    let H := T.obj (L.residualProductTarget D)
    let f := (T.map (L.residualProductMap D m hm)).left
    ∃ V : H.left.affineOpens, (V.1 : Set H.left).Nonempty ∧ IsIntegral V.1.toScheme ∧
      ∃ hD : IsDomain Γ(H.left,V.1),
        letI := hD
        let B := Γ(H.left,V.1)
        let R := Γ(X,f ⁻¹ᵁ V.1)
        let g := f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl
        letI : Algebra B R := g.hom.toAlgebra
        ∃ a : B, ∃ ha : a ≠ 0,
          (H.left.basicOpen a : Set H.left).Nonempty ∧
          (∀ r : R, FlatClosure.genericMap B (FractionRing B) R r = 0 → a • r = 0) ∧
          Function.Injective (UniformGenericTorsion.localizedMap B (FractionRing B) R a ha) ∧
          (∀ r : R, algebraMap R (Localization.Away (algebraMap B R a)) r = 0 ↔
            FlatClosure.genericMap B (FractionRing B) R r = 0) ∧
          Module.IsTorsionFree B (Localization.Away (algebraMap B R a)) ∧
          f ⁻¹ᵁ H.left.basicOpen a = X.basicOpen (g a) ∧
          let S := Γ(X,X.basicOpen (g a))
          letI : Algebra R S :=
            (X.presheaf.map (homOfLE (X.basicOpen_le (g a))).op).hom.toAlgebra
          letI : Algebra B S := ((algebraMap R S).comp (algebraMap B R)).toAlgebra
          IsLocalization.Away (algebraMap B R a) S ∧ Module.IsTorsionFree B S := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let X := (T.obj (L.componentResidueObject D m)).left
  let H := T.obj (L.residualProductTarget D)
  let f := (T.map (L.residualProductMap D m hm)).left
  obtain ⟨V,hV,hI,hD,hN,hA,hFT⟩ := L.residualProductMap_baseChange_integralChart D K m hm
  letI := hD
  letI := hN
  let B := Γ(H.left,V.1)
  let R := Γ(X,f ⁻¹ᵁ V.1)
  let g := f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl
  letI : Algebra B R := g.hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp hFT
  obtain ⟨a,ha,h,hT⟩ := UniformGenericTorsion.finiteType_denominator B (FractionRing B) R
  have hE := UniformGenericTorsion.localizedMap_injective B (FractionRing B) R a ha h
  have hC := UniformGenericTorsion.coefficient_eq_zero_iff B (FractionRing B) R a ha h
  letI := L.residualProductField_reduced D K
  have hW : (H.left.basicOpen a : Set H.left).Nonempty := by
    by_contra he
    exact ha ((basicOpen_eq_bot_iff a).mp ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))
  have hP : f ⁻¹ᵁ H.left.basicOpen a = X.basicOpen (g a) := by
    simpa only [Scheme.Hom.app_eq_appLE] using f.preimage_basicOpen a
  refine ⟨V,hV,hI,hD,a,ha,hW,h,hE,hC,hT,hP,?_⟩
  let S := Γ(X,X.basicOpen (g a))
  letI : Algebra R S :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (g a))).op).hom.toAlgebra
  letI : Algebra B S := ((algebraMap R S).comp (algebraMap B R)).toAlgebra
  letI : IsScalarTower B R S := IsScalarTower.of_algebraMap_eq (fun b => rfl)
  letI : IsLocalization.Away (algebraMap B R a) S := hA.isLocalization_basicOpen (g a)
  exact ⟨inferInstance,UniformGenericTorsion.localization_torsionFree B R a
    (fun r hr => h r ((FlatClosure.mem_ideal_iff B (FractionRing B) R r).mpr hr)) S⟩
end LocalDensityMass.BasedLattice
