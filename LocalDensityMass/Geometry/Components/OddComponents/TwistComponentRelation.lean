import LocalDensityMass.Lattice.HyperbolicIntegralPointExtension
import LocalDensityMass.Geometry.Components.OddComponents.TwistPlanePointProduct
import LocalDensityMass.Geometry.Components.OddComponents.OddComponentBetaSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSectionSmoothness
import Mathlib.Data.Finset.Sort

/-! The odd relation implies the component identity of the twist point. -/
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

section Reflection

variable {k : ℕ} (t : Fin k → ℕ) (i : ℕ)
variable (v : L.normLattice D.uniformizer i)
variable (hv : IsUnit (L.integralQValue D.uniformizer i v))
local notation "M" => multiHyperbolicSum D L t
local notation "hπ" => D.uniformizer_irreducible.ne_zero

private theorem multiHyperbolicReflection_pairing (x : Fin n → A) (y : Fin k → Fin 2 → A) :
    (M).h (twistCoordinates ((v : Fin n → A), (0 : Fin k → Fin 2 → A)))
      (twistCoordinates (x, y)) = L.h v x := by
  rw [multiHyperbolicSum_pairing]
  simp

private def multiHyperbolicReflectionVector : (M).normLattice D.uniformizer i := by
  refine ⟨twistCoordinates ((v : Fin n → A), (0 : Fin k → Fin 2 → A)), ?_, ?_⟩
  · intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := twistCoordinates.surjective z
    rw [L.multiHyperbolicReflection_pairing D t i v x y]
    exact v.property.1 x
  · change (2 * D.uniformizer ^ i) ∣
      (M).h (twistCoordinates ((v : Fin n → A), (0 : Fin k → Fin 2 → A)))
        (twistCoordinates ((v : Fin n → A), (0 : Fin k → Fin 2 → A)))
    rw [L.multiHyperbolicReflection_pairing D t i v v 0]
    exact v.property.2

local notation "vₘ" => L.multiHyperbolicReflectionVector D t i v

private theorem multiHyperbolicReflection_norm :
    (M).integralQValue D.uniformizer i vₘ = L.integralQValue D.uniformizer i v := by
  have htwo : (2 : A) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  apply mul_left_cancel₀ (mul_ne_zero htwo (pow_ne_zero i hπ))
  rw [(M).integralQValue_spec, L.integralQValue_spec]
  exact L.multiHyperbolicReflection_pairing D t i v v 0

include hv in
private theorem multiHyperbolicReflection_unit : IsUnit ((M).integralQValue D.uniformizer i vₘ) :=
  (L.multiHyperbolicReflection_norm D t i v).symm ▸ hv

local notation "hvₘ" => L.multiHyperbolicReflection_unit D t i v hv

private theorem multiHyperbolicReflection_coefficient (x : Fin n → A) (y : Fin k → Fin 2 → A) :
    (M).reflectionCoefficient D.uniformizer i hπ vₘ hvₘ (twistCoordinates (x, y)) =
      L.reflectionCoefficient D.uniformizer i hπ v hv x := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hπ) hv.ne_zero)
  let c := (M).reflectionCoefficient D.uniformizer i hπ vₘ hvₘ (twistCoordinates (x, y))
  calc
    _ = D.uniformizer ^ i * (M).integralQValue D.uniformizer i vₘ * c :=
      congrArg (fun q : A => D.uniformizer ^ i * q * c) (L.multiHyperbolicReflection_norm D t i v).symm
    _ = (M).h vₘ (twistCoordinates (x, y)) := (M).reflectionCoefficient_spec D.uniformizer i hπ vₘ hvₘ _
    _ = L.h v x := L.multiHyperbolicReflection_pairing D t i v x y
    _ = _ := (L.reflectionCoefficient_spec D.uniformizer i hπ v hv x).symm

private theorem multiHyperbolicReflection_linear (x : Fin n → A) (y : Fin k → Fin 2 → A) :
    (M).reflectionLinear D.uniformizer i hπ vₘ hvₘ (twistCoordinates (x, y)) =
      twistCoordinates (L.reflectionLinear D.uniformizer i hπ v hv x, y) := by
  rw [(M).reflectionLinear_apply, L.reflectionLinear_apply,
    L.multiHyperbolicReflection_coefficient D t i v hv]
  let c := L.reflectionCoefficient D.uniformizer i hπ v hv x
  let w : (Fin n → A) × (Fin k → Fin 2 → A) := (v, 0)
  change twistCoordinates (x, y) - c • twistCoordinates w =
    twistCoordinates (x - c • (v : Fin n → A), y)
  have h : (x, y) - c • w = (x - c • (v : Fin n → A), y) := by
    apply Prod.ext
    · rfl
    · change y - c • (0 : Fin k → Fin 2 → A) = y
      simp
  calc
    _ = twistCoordinates (x, y) - twistCoordinates (c • w) :=
      congrArg (fun z => twistCoordinates (x, y) - z) (map_smul twistCoordinates c w).symm
    _ = twistCoordinates ((x, y) - c • w) :=
      (map_sub twistCoordinates (x, y) (c • w)).symm
    _ = _ := congrArg (fun z => twistCoordinates z) h

local notation "rₗ" => L.integralReflectionNaivePoint D.uniformizer i hπ v hv
local notation "rₘ" => integralReflectionNaivePoint (n := n + 2 * k) M D.uniformizer i hπ vₘ hvₘ

private theorem multiHyperbolicReflection_naivePoint :
    L.hyperbolicNaivePoint D t rₗ = rₘ := by
  apply NaiveOrthogonal.Point.matrix_injective (M).gram
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := twistCoordinates.surjective z
  change (L.hyperbolicNaivePoint D t rₗ).matrix *ᵥ twistCoordinates (x, y) =
    (rₘ).matrix *ᵥ twistCoordinates (x, y)
  rw [L.hyperbolicNaivePoint_matrix, hyperbolicMatrixExtension_coordinates,
    (M).integralReflectionNaivePoint_apply D.uniformizer i hπ vₘ hvₘ]
  exact (congrArg (fun w => twistCoordinates (w, y))
    (L.integralReflectionNaivePoint_apply D.uniformizer i hπ v hv x)).trans
      (L.multiHyperbolicReflection_linear D t i v hv x y).symm

local instance twistRelationAmbientGroup (m : ℕ) : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m

/-- A plane reflection and the extension of an old reflection at its scale have
the same ambient component, by the representative-independence law. -/
theorem hyperbolicGeometricComponentHom_reflectionPlane
    (mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
    (j : Fin k) (v : L.normLattice D.uniformizer (t j))
    (hv : IsUnit (L.integralQValue D.uniformizer (t j) v)) :
    L.hyperbolicGeometricComponentHom D t mL mM hmL
      (L.reflectionComponentElement D mL (t j)
        (L.unitNormalizedNorm_mem_residualIndices D (t j) v hv)) =
    (M).integralIsometryComponentHom D mM (twistPlaneReflectionPoint D L t j) := by
  let w := L.multiHyperbolicReflectionVector D t (t j) v
  have hw := L.multiHyperbolicReflection_unit D t (t j) v hv
  have hp : IsUnit ((M).integralQValue D.uniformizer (t j) (twistVector D L t j)) := by
    rw [twistVector_integralQValue]
    exact isUnit_one
  rw [← L.integralIsometryComponentHom_reflection D mL (t j) v hv,
    L.hyperbolicGeometricComponentHom_integralPoint D t mL mM hmL,
    L.multiHyperbolicReflection_naivePoint D t (t j) v hv]
  exact ((M).integralIsometryComponentHom_reflection D mM (t j) w hw).trans
    ((M).integralIsometryComponentHom_reflection D mM (t j) (twistVector D L t j) hp).symm

end Reflection

section CoordinateAlgebra

variable (mL : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
variable (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

attribute [local instance] nativeBinaryUGroup nativeBinaryUAffine nativeBinaryUFinite nativeBinaryGLabels

local notation "labelInclusion" => L.uComponentLabelsToAmbientOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups

section AmbientValue

attribute [local instance] nativeBinaryLabelsGroup nativeBinaryLabelsFinite nativeBinaryLabelsFintype nativeBinaryLabelsDecidable
  nativeBinaryGFinite nativeBinaryGFintype nativeBinaryGDecidable
  nativeBinaryFunctionUGroup nativeBinaryFunctionGGroup nativeBinaryPiUGroup nativeBinaryPiGGroup

/-- The odd label has the ambient reflection value. -/
theorem oddComponentLabel_ambient (j : ↥(L.oddResidualIndices D)) :
    labelInclusion (L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j) =
      L.reflectionComponentElement D mL j.val (Finset.mem_filter.mp j.property).1 := by
  let z := L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j
  let c := L.reflectionComponentElement D mL j.val (Finset.mem_filter.mp j.property).1
  let u := L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
  let a := L.constantComponentSchemeIso D mL hmL
  let b := L.reducedKernelComponentsToAmbient D mL hmL
  let f := L.uConstantAmbientMapOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
  letI : GrpObj (affine (A := κ) (L.geometricComponentGroup D mL → κ)) :=
    FiniteFunctionGroup.schemeGroup
  have hf : IsMonHom f := L.nativeBinaryAmbientMapHom D mL hmL Smoothness ReductiveGroups
  have h := L.oddUComponentLabel_value_of_smoothness_and_centre D mL hmL Smoothness ReductiveGroups j
  change FiniteFunctionGroup.evaluationFieldHom (k := κ) (E := κ) z ≫ u.hom =
    L.oddUComponentPointOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j at h
  rw [FiniteFunctionGroup.evaluationFieldHom_value] at h
  change affineMap (Pi.evalAlgHom κ (fun _ => κ) z) ≫ u.hom = _ at h
  have he := @FiniteFunctionGroup.labelHom_evaluation κ _ _ _ _ _ _ _ _ _ f hf z
  change affineMap (Pi.evalAlgHom κ (fun _ => κ) z) ≫ (u.hom ≫ (b ≫ a.inv)) =
    affineMap (Pi.evalAlgHom κ (fun _ => κ) (labelInclusion z)) at he
  apply (FiniteFunctionGroup.evaluationFieldHom_injective
    (k := κ) (E := κ) (C := L.geometricComponentGroup D mL))
  rw [FiniteFunctionGroup.evaluationFieldHom_value, FiniteFunctionGroup.evaluationFieldHom_value]
  change affineMap (Pi.evalAlgHom κ (fun _ => κ) (labelInclusion z)) =
    affineMap (Pi.evalAlgHom κ (fun _ => κ) c)
  calc
    _ = _ := he.symm
    _ = (L.oddUComponentPointOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j ≫ b) ≫ a.inv := by
      rw [← Category.assoc, h, ← Category.assoc]
    _ = L.constantRationalLabelPoint D mL hmL c ≫ a.inv :=
      congrArg (· ≫ a.inv)
        (L.oddUComponentPoint_triangle_of_smoothness_and_centre D mL hmL Smoothness ReductiveGroups j)
    _ = _ := by
      rw [← L.constantRationalLabelPoint_factor D mL hmL c, Category.assoc,
        a.hom_inv_id, Category.comp_id]

end AmbientValue

/-- The product relation on the odd classes makes the twist involution trivial in the ambient component group of the full sum. -/
theorem twistInvolution_component_eq_one_of_relation (mM : ℕ)
    (T : Finset ℕ) (hT : T ⊆ L.oddResidualIndices D)
    (relation :
      letI := L.uComponentCommGroupOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
      (∏ j : ↥T, L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
        ⟨j.val, hT j.property⟩) = 1) :
    let t : Fin T.card → ℕ := fun j => ((T.orderIsoOfFin rfl) j).val
    letI := (multiHyperbolicSum D L t).componentGroupStructure D mM
    (multiHyperbolicSum D L t).integralIsometryComponentHom D mM
      (twistInvolutionNaivePoint D L t) = 1 := by
  classical
  let enumerate := (T.orderIsoOfFin rfl).toEquiv
  let t : Fin T.card → ℕ := fun j => (enumerate j).val
  let M := multiHyperbolicSum D L t
  let labelGroup := L.uComponentCommGroupOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
  letI := labelGroup
  letI := M.componentGroupStructure D mM
  let f := (L.hyperbolicGeometricComponentHom D t mL mM hmL).comp labelInclusion
  let C := M.integralIsometryComponentHom D mM
  let labels := fun j : ↥T =>
    L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups ⟨j.val, hT j.property⟩
  let indices := (List.ofFn fun j : Fin T.card => j).reverse
  have hlabels : (indices.map (labels ∘ enumerate)).prod = 1 := by
    dsimp only [indices]
    letI : Std.Commutative (fun x y : ComponentGalois.Labels (K := AlgebraicClosure κ)
        (L.residualReducedKernelObject D mL hmL) => x * y) :=
      ⟨@mul_comm _ labelGroup.toCommMonoid.toCommSemigroup.toCommMagma⟩
    rw [List.map_reverse, List.prod_reverse, List.map_ofFn]
    exact (Fin.prod_ofFn (fun j => labels (enumerate j))).trans
      ((Fintype.prod_equiv enumerate _ labels (fun _ => rfl)).trans relation)
  have hplane (j : Fin T.card) :
      f (labels (enumerate j)) = C (twistPlaneReflectionPoint D L t j) := by
    have hj := (Finset.mem_filter.mp (hT (enumerate j).property)).1
    obtain ⟨v, hv⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D (t j) hj
    change L.hyperbolicGeometricComponentHom D t mL mM hmL
      (labelInclusion (labels (enumerate j))) = _
    rw [show labelInclusion (labels (enumerate j)) =
      L.reflectionComponentElement D mL (t j) hj from
        L.oddComponentLabel_ambient D mL hmL Smoothness ReductiveGroups
          ⟨t j, hT (enumerate j).property⟩]
    exact L.hyperbolicGeometricComponentHom_reflectionPlane D t mL mM hmL j v hv
  change C (twistInvolutionNaivePoint D L t) = 1
  calc
    _ = C ((indices.map (twistPlaneReflectionPoint D L t)).prod) :=
      congrArg C (twistInvolutionNaivePoint_eq_planeProduct D L t)
    _ = (indices.map (fun j => C (twistPlaneReflectionPoint D L t j))).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    _ = (indices.map (fun j => f (labels (enumerate j)))).prod := by
      simp only [hplane]
    _ = f ((indices.map (labels ∘ enumerate)).prod) := by
      rw [map_list_prod, List.map_map]
      rfl
    _ = _ := by rw [hlabels, map_one]

end CoordinateAlgebra
end LocalDensityMass.BasedLattice
