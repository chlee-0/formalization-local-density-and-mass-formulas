import LocalDensityMass.Foundations.GroupSchemes.ProjectiveOrbitComparison
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- The literal OLD quotient chart algebra is finite type, with no affine-space replacement. -/
theorem chartRing_finiteType (i : Fin n) : Algebra.FiniteType k (chartRing (k := k) i) := by
  change Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ chartIdeal i)
  infer_instance

/-- Finite affine atlas of the same EXISTING ambient gluing. -/
def ambientAffineCover : (targetChartGlued (k := k) (n := n)).OpenCover :=
  OpenAtlasCartesian.chartCover
    (fun i : Fin n => (affine (A := k) (chartRing (k := k) i)).left)
    targetChartGluedChart targetChartGluedChart_joint

theorem targetChartGluedBase_locallyFiniteType :
    LocallyOfFiniteType (targetChartGluedBase (k := k) (n := n)) := by
  let U := ambientAffineCover (k := k) (n := n)
  haveI : ∀ i : U.I₀, IsAffine (U.X i) := fun i => inferInstanceAs (IsAffine (Spec (CommRingCat.of (chartRing (k := k) (show Fin n from i)))) )
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) U
  intro i
  apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
  change LocallyOfFiniteType (targetChartGluedChart (k := k) (show Fin n from i) ≫ targetChartGluedBase (k := k) (n := n))
  rw [targetChartGluedChart_base (k := k) (show Fin n from i)]
  letI := chartRing_finiteType (k := k) (show Fin n from i)
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem targetChartGlued_compact : CompactSpace (targetChartGlued (k := k) (n := n)) := by
  let U := ambientAffineCover (k := k) (n := n)
  haveI : Finite U.I₀ := inferInstanceAs (Finite (Fin n))
  haveI : ∀ i : U.I₀, CompactSpace (U.X i) := fun i => by
    change CompactSpace (Spec (CommRingCat.of (chartRing (k := k) (show Fin n from i))))
    infer_instance
  exact U.compactSpace

theorem targetChartGluedBase_quasiCompact :
    QuasiCompact (targetChartGluedBase (k := k) (n := n)) := by
  letI := targetChartGlued_compact (k := k) (n := n)
  exact quasiCompact_of_compactSpace _

/-- Coordinate ring map for the literal chart-pair diagonal. -/
def ambientPairAlgebraMap (i j : Fin n) :
    chartRing (k := k) i ⊗[k] chartRing (k := k) j →ₐ[k] overlapRing (k := k) i j :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k (chartRing (k := k) i) _)
    (transitionBase i j) (fun _ _ => Commute.all _ _)

/-- The opposite chart supplies exactly the inverse of the first chart's denominator. -/
theorem ambientPair_denominator_inverse (i j : Fin n) :
    overlapCoordinate (k := k) i j j * transitionBase i j (coordinate j i) = 1 := by
  rw [transitionBase_coordinate]
  change overlapCoordinate i j j * (overlapCoordinate i j i * inverse _ _) = 1
  rw [overlapCoordinate_self,one_mul,mul_inverse]

/-- Every whole overlap-ring element is the image of a chart tensor. -/
theorem ambientPairAlgebraMap_surjective (i j : Fin n) :
    Function.Surjective (ambientPairAlgebraMap (k := k) i j) := by
  intro z
  let a := IsLocalization.Away.sec (coordinate (k := k) i j) z
  have ha := IsLocalization.Away.sec_spec (coordinate (k := k) i j) z
  refine ⟨a.1 ⊗ₜ[k] ((coordinate j i) ^ a.2), ?_⟩
  refine (Algebra.TensorProduct.lift_tmul (R := k) (S := k)
    (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j))
    (transitionBase (k := k) i j) (fun _ _ => Commute.all _ _) a.1 ((coordinate (k := k) j i) ^ a.2)).trans ?_
  change algebraMap (chartRing (k := k) i) (overlapRing (k := k) i j) a.1 *
    transitionBase i j ((coordinate j i) ^ a.2) = z
  rw [map_pow, ← ha, map_pow]
  change z * overlapCoordinate i j j ^ a.2 * transitionBase i j (coordinate j i) ^ a.2 = z
  rw [mul_assoc, ← mul_pow, ambientPair_denominator_inverse, one_pow, mul_one]

/-- Chart-pair diagonal into the product over Spec k. -/
def ambientPairSchemeMap (i j : Fin n) :
    (affine (A := k) (overlapRing (k := k) i j)).left ⟶
      pullback (affine (A := k) (chartRing (k := k) i)).hom
        (affine (A := k) (chartRing (k := k) j)).hom :=
  Spec.map (CommRingCat.ofHom (ambientPairAlgebraMap (k := k) i j).toRingHom) ≫
    (pullbackSpecIso k (chartRing (k := k) i) (chartRing (k := k) j)).inv

theorem ambientPairSchemeMap_fst (i j : Fin n) :
    ambientPairSchemeMap (k := k) i j ≫ pullback.fst (affine (A := k) (chartRing (k := k) i)).hom
      (affine (A := k) (chartRing (k := k) j)).hom = targetChartInclusion i j := by
  simp only [ambientPairSchemeMap, affine, Over.mk_hom]
  rw [Category.assoc,pullbackSpecIso_inv_fst k (chartRing (k := k) i) (chartRing (k := k) j),← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact congrArg (fun f : chartRing (k := k) i →ₐ[k] overlapRing (k := k) i j => f a)
    (Algebra.TensorProduct.lift_comp_includeLeft (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j))
      (transitionBase (k := k) i j) (fun _ _ => Commute.all _ _))

theorem ambientPairSchemeMap_snd (i j : Fin n) :
    ambientPairSchemeMap (k := k) i j ≫ pullback.snd (affine (A := k) (chartRing (k := k) i)).hom
      (affine (A := k) (chartRing (k := k) j)).hom =
      (overlapSchemeIso (k := k) i j).hom.left ≫ targetChartInclusion j i := by
  simp only [ambientPairSchemeMap, affine, Over.mk_hom]
  rw [Category.assoc,pullbackSpecIso_inv_snd k (chartRing (k := k) i) (chartRing (k := k) j),← Spec.map_comp]
  simp only [overlapSchemeIso, targetChartInclusion, localizationInclusion, affineMap, Over.homMk_left]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  have ht : (transition (k := k) i j).comp
      (IsScalarTower.toAlgHom k (chartRing (k := k) j) (overlapRing (k := k) j i)) =
      transitionBase (k := k) i j := by
    apply chartHom_ext
    intro l
    change transition (k := k) i j (overlapCoordinate j i l) = transitionBase i j (coordinate j l)
    rw [transition_coordinate,transitionBase_coordinate]
  have hl := Algebra.TensorProduct.lift_comp_includeRight'
    (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j))
    (transitionBase (k := k) i j) (fun _ _ => Commute.all _ _)
  exact congrArg (fun f : chartRing (k := k) j →ₐ[k] overlapRing (k := k) i j => f a) (hl.trans ht.symm)


theorem ambientPairSchemeMap_closedImmersion (i j : Fin n) :
    IsClosedImmersion (ambientPairSchemeMap (k := k) i j) := by
  haveI := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (ambientPairAlgebraMap (k := k) i j).toRingHom)
    (ambientPairAlgebraMap_surjective i j)
  exact IsClosedImmersion.comp _ _

/-- The chart intersection has a closed diagonal into the chart product. -/
theorem ambientChartPair_closedImmersion (i j : Fin n) :
    IsClosedImmersion (pullback.mapDesc (targetChartGluedChart (k := k) i)
      (targetChartGluedChart (k := k) j) (targetChartGluedBase (k := k) (n := n))) := by
  let e := (targetChartGluedChart_square (k := k) i j).isoPullback
  let c := pullback.congrHom (targetChartGluedChart_base (k := k) i)
    (targetChartGluedChart_base (k := k) j)
  have he : e.hom ≫ pullback.mapDesc (targetChartGluedChart (k := k) i)
      (targetChartGluedChart (k := k) j) (targetChartGluedBase (k := k) (n := n)) ≫ c.hom =
      ambientPairSchemeMap (k := k) i j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, c, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
        Category.comp_id, pullback.mapDesc, ambientPairSchemeMap_fst]
      exact (targetChartGluedChart_square (k := k) i j).isoPullback_hom_fst
    · simp only [Category.assoc, c, pullback.congrHom_hom, pullback.map, pullback.lift_snd,
        Category.comp_id, pullback.mapDesc, ambientPairSchemeMap_snd]
      exact (targetChartGluedChart_square (k := k) i j).isoPullback_hom_snd
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp
  apply (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ c.hom).mp
  rw [Category.assoc,he]
  exact ambientPairSchemeMap_closedImmersion i j

/-- Separatedness of the same EXISTING ambient gluing, via its diagonal. -/
theorem targetChartGluedBase_separated :
    IsSeparated (targetChartGluedBase (k := k) (n := n)) := by
  let U := ambientAffineCover (k := k) (n := n)
  haveI : ∀ i : U.I₀, IsAffine (U.X i) := fun i =>
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (chartRing (k := k) (show Fin n from i)))))
  let Q : AffineTargetMorphismProperty := fun X _ f => IsAffine X ∧ Function.Surjective f.appTop
  haveI : HasAffineProperty @IsClosedImmersion Q := IsClosedImmersion.hasAffineProperty
  haveI : Q.IsLocal := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  have hd : Q.diagonal (targetChartGluedBase (k := k) (n := n)) := by
    apply AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) (targetChartGluedBase (k := k) (n := n)) U
    intro i j
    exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
      (ambientChartPair_closedImmersion (k := k) (show Fin n from i) (show Fin n from j))
  exact ⟨(HasAffineProperty.diagonal_iff @IsClosedImmersion (Q := Q)).mp hd⟩

/-- Finite type survives every Scheme base change. -/
theorem targetChartGluedBaseChange_locallyFiniteType {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := k)) :
    LocallyOfFiniteType (pullback.snd (targetChartGluedBase (k := k) (n := n)) t) := by
  letI := targetChartGluedBase_locallyFiniteType (k := k) (n := n)
  infer_instance

theorem targetChartGluedBaseChange_quasiCompact {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := k)) :
    QuasiCompact (pullback.snd (targetChartGluedBase (k := k) (n := n)) t) := by
  letI := targetChartGluedBase_quasiCompact (k := k) (n := n)
  infer_instance

theorem targetChartGluedBaseChange_separated {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := k)) :
    IsSeparated (pullback.snd (targetChartGluedBase (k := k) (n := n)) t) := by
  letI := targetChartGluedBase_separated (k := k) (n := n)
  infer_instance

end LocalDensityMass.RepresentationProjectiveCharts
