import LocalDensityMass.Foundations.Unipotence.AffineFiniteAdditiveSubgroup
import LocalDensityMass.Foundations.FlatDescent.FinitePolynomialTensorLift
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleDiagonal
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteQuotientCocycleReflection
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageScheme
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Foundations.Representations.LeadingLinearEquivariance

/-! The monic defining polynomial of a whole finite closed additive
subgroup is additive. No reducedness or characteristic assumption is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Module
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.ClosedGaQuotientPolynomial
open PolynomialCocycleHalving
universe u
variable {k : Type u} [Field k]

def defect (P : Polynomial k) : PairRing (R := k) :=
  Polynomial.aeval (X 0 + X 1) P - Polynomial.aeval (X 0) P - Polynomial.aeval (X 1) P

/-- Linear substitution retains the univariate degree bound. -/
theorem evaluation_degree (P : Polynomial k) (x : PairRing (R := k))
    (hx : x.totalDegree ≤ 1) : (Polynomial.aeval x P).totalDegree ≤ P.natDegree := by
  classical
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
  apply totalDegree_finsetSum_le
  intro i hi
  change (MvPolynomial.C (P.coeff i) * x ^ i).totalDegree ≤ P.natDegree
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left i hx).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem defect_degree (P : Polynomial k) : (defect P).totalDegree ≤ P.natDegree := by
  have hx := degree_variable_le (R := k) (0 : Fin 2)
  have hy := degree_variable_le (R := k) (1 : Fin 2)
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le
      (evaluation_degree P _ ((totalDegree_add _ _).trans (max_le hx hy)))
      (evaluation_degree P _ hx))) (evaluation_degree P _ hy))

theorem substitute_evaluation (P : Polynomial k) (x y z : PairRing (R := k)) :
    sub x y (Polynomial.aeval z P) = Polynomial.aeval (sub x y z) P := by
  have h : (sub x y).comp (Polynomial.aeval z) = Polynomial.aeval (sub x y z) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h P

/-- Both whole axis polynomials vanish, including the constant term. -/
theorem defect_axes (P : Polynomial k) (h0 : P.coeff 0 = 0) :
    sub (0 : PairRing (R := k)) (X 1) (defect P) = 0 ∧ sub (X 0 : PairRing (R := k)) 0 (defect P) = 0 := by
  have hz : Polynomial.aeval (0 : PairRing (R := k)) P = 0 := by
    simp [Polynomial.aeval_def,Polynomial.eval₂_at_zero,h0]
  constructor <;> simp only [defect,_root_.map_sub,substitute_evaluation]
  · simp [sub,hz]
  · simp [sub,hz]

/-- A polynomial with zero axes and total degree at most n has strict bounds
in each of its two coordinates. -/
theorem bounded_of_zero_axes (p : PairRing (R := k)) (n : ℕ)
    (hd : p.totalDegree ≤ n) (hl : leftZero p = 0) (hr : rightZero p = 0) :
    p ∈ FinitePolynomialTensorLift.bounded n := by
  intro d hs i
  have hn : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hleft : d 0 ≠ 0 := by
    intro hz
    have he : d = Finsupp.single 1 (d 1) := by
      ext j
      fin_cases j <;> simp [hz]
    have hc : p.coeff (Finsupp.single 1 (d 1)) = 0 := by
      rw [← leftZero_coefficient,hl]
      rfl
    exact hn ((congrArg p.coeff he).trans hc)
  have hright : d 1 ≠ 0 := by
    intro hz
    have he : d = Finsupp.single 0 (d 0) := by
      ext j
      fin_cases j <;> simp [hz]
    have hc : p.coeff (Finsupp.single 0 (d 0)) = 0 := by
      rw [← rightZero_coefficient,hr]
      rfl
    exact hn ((congrArg p.coeff he).trans hc)
  have ht : d 0 + d 1 ≤ n := by
    rw [← pair_weight]
    exact (le_totalDegree hs).trans hd
  fin_cases i
  · change d 0 < n
    omega
  · change d 1 < n
    omega

/-- The additivity defect has its strict bounds, not a supplied certificate. -/
theorem defect_bounded (P : Polynomial k) (h0 : P.coeff 0 = 0) :
    defect P ∈ FinitePolynomialTensorLift.bounded P.natDegree := by
  obtain ⟨hl,hr⟩ := defect_axes P h0
  apply bounded_of_zero_axes _ _ (defect_degree P)
  · apply (FiniteQuotientCocycleReflection.lineEmbed_injective (k := k) 1)
    simpa [FiniteQuotientCocycleReflection.left_embed] using hl
  · apply (FiniteQuotientCocycleReflection.lineEmbed_injective (k := k) 0)
    simpa [FiniteQuotientCocycleReflection.right_embed] using hr


/-- The genuine counit forces the constant coefficient to vanish. -/
theorem constant_zero (P : Polynomial k) (ε : AdjoinRoot P →ₐ[k] k)
    (hε : ε (AdjoinRoot.root P) = 0) : P.coeff 0 = 0 := by
  have h := AdjoinRoot.aeval_algHom_eq_zero P ε
  simpa only [hε,Polynomial.aeval_def,Polynomial.eval₂_at_zero,
    Algebra.algebraMap_self, RingHom.id_apply] using h

/-- The genuine primitive-root coproduct kills the whole additivity defect. -/
theorem defect_evaluate_zero (P : Polynomial k)
    (δ : AdjoinRoot P →ₐ[k] AdjoinRoot P ⊗[k] AdjoinRoot P)
    (hδ : δ (AdjoinRoot.root P) = 1 ⊗ₜ[k] AdjoinRoot.root P + AdjoinRoot.root P ⊗ₜ[k] 1) :
    FinitePolynomialTensorLift.evaluate P (defect P) = 0 := by
  have hd := AdjoinRoot.aeval_algHom_eq_zero P δ
  have hl := AdjoinRoot.aeval_algHom_eq_zero P
    (Algebra.TensorProduct.includeLeft : AdjoinRoot P →ₐ[k] AdjoinRoot P ⊗[k] AdjoinRoot P)
  have hr := AdjoinRoot.aeval_algHom_eq_zero P
    (Algebra.TensorProduct.includeRight : AdjoinRoot P →ₐ[k] AdjoinRoot P ⊗[k] AdjoinRoot P)
  simp only [hδ] at hd
  simp only [defect,_root_.map_sub,← Polynomial.aeval_algHom_apply,map_add]
  simp only [FinitePolynomialTensorLift.evaluate,MvPolynomial.aeval_X,ite_true,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change Polynomial.aeval (AdjoinRoot.root P ⊗ₜ[k] 1 + 1 ⊗ₜ[k] AdjoinRoot.root P) P -
    Polynomial.aeval (AdjoinRoot.root P ⊗ₜ[k] 1) P -
    Polynomial.aeval (1 ⊗ₜ[k] AdjoinRoot.root P) P = 0
  rw [add_comm] at hd
  change Polynomial.aeval (AdjoinRoot.root P ⊗ₜ[k] 1) P = 0 at hl
  change Polynomial.aeval (1 ⊗ₜ[k] AdjoinRoot.root P) P = 0 at hr
  rw [hd,hl,hr,sub_zero,sub_zero]

/-- Whole quotient tensors detect the entire defining polynomial's additivity. -/
theorem defining_defect_zero (P : Polynomial k) (hP : P.Monic)
    (δ : AdjoinRoot P →ₐ[k] AdjoinRoot P ⊗[k] AdjoinRoot P)
    (ε : AdjoinRoot P →ₐ[k] k)
    (hδ : δ (AdjoinRoot.root P) = 1 ⊗ₜ[k] AdjoinRoot.root P + AdjoinRoot.root P ⊗ₜ[k] 1)
    (hε : ε (AdjoinRoot.root P) = 0) : defect P = 0 :=
  (FinitePolynomialTensorLift.evaluate_zero_iff P hP _
    (defect_bounded P (constant_zero P ε hε))).mp (defect_evaluate_zero P δ hδ)

/-- Additivity holds in every receiving algebra, including zero and nilpotent algebras. -/
theorem additive_of_defect_zero (P : Polynomial k) (hP : defect P = 0)
    (S : Type u) [CommRing S] [Algebra k S] (x y : S) :
    Polynomial.aeval (x+y) P = Polynomial.aeval x P + Polynomial.aeval y P := by
  let f : PairRing (R := k) →ₐ[k] S := MvPolynomial.aeval fun i : Fin 2 => if i=0 then x else y
  have h := congrArg f hP
  simp only [defect,_root_.map_sub,← Polynomial.aeval_algHom_apply,map_add,map_zero] at h
  have hx : f (X 0) = x := by simp [f]
  have hy : f (X 1) = y := by simp [f]
  rw [hx,hy] at h
  have he := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  exact he.trans (add_comm _ _)
end LocalDensityMass.ClosedGaQuotientPolynomial

namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [Module.Finite k R] [GrpObj (affine (A := k) R)]
local instance quotientPolynomialGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]

/-- The same monic defining polynomial is actually additive. -/
theorem polynomial_defect_zero : ClosedGaQuotientPolynomial.defect (polynomial R j) = 0 :=
  ClosedGaQuotientPolynomial.defining_defect_zero _ (polynomial_monic R j)
    (delta R j) (epsilon R j) (delta_root R j) (epsilon_root R j)

/-- The polynomial, not a replacement with the same radical, is additive on every algebra. -/
theorem polynomial_additive (S : Type u) [CommRing S] [Algebra k S] (x y : S) :
    Polynomial.aeval (x+y) (polynomial R j) =
      Polynomial.aeval x (polynomial R j) + Polynomial.aeval y (polynomial R j) :=
  ClosedGaQuotientPolynomial.additive_of_defect_zero _ (polynomial_defect_zero R j) S x y
end LocalDensityMass.AffineFiniteAdditiveSubgroup

namespace LocalDensityMass.ClosedGaQuotientPolynomial
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
local instance quotientMapGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance quotientGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
local instance quotientGaFT : LocallyOfFiniteType (AdditiveGroupScheme.object k).hom := AdditiveGroupScheme.projection_finiteType k
local instance quotientGaSmooth : Smooth (AdditiveGroupScheme.object k).hom := AdditiveGroupScheme.projection_smooth k

/-- The universal additive coordinate is primitive in the group. -/
theorem ga_coordinate_primitive : comultiplication (A := k) (AdditiveGroupScheme.Ring k)
    (AdditiveGroupScheme.coordinate k) =
    1 ⊗ₜ[k] AdditiveGroupScheme.coordinate k + AdditiveGroupScheme.coordinate k ⊗ₜ[k] 1 := by
  have he : AffinePrimitiveAdditiveMap.map (AdditiveGroupScheme.Ring k)
      (AdditiveGroupScheme.coordinate k) = 𝟙 (AdditiveGroupScheme.object k) := by
    simpa only [AffineGroupCoalgebra.coordinates_id,AlgHom.id_apply] using
      AffinePrimitiveAdditiveMap.map_coordinate (AdditiveGroupScheme.Ring k) (𝟙 (AdditiveGroupScheme.object k))
  let : IsMonHom (AffinePrimitiveAdditiveMap.map (AdditiveGroupScheme.Ring k)
      (AdditiveGroupScheme.coordinate k)) := by rw [he]; infer_instance
  exact AffinePrimitiveAdditiveMap.comul_of_isMonHom _ _

/-- The monic polynomial evaluated at the Ga coordinate. -/
def value (P : Polynomial k) : AdditiveGroupScheme.Ring k :=
  Polynomial.aeval (AdditiveGroupScheme.coordinate k) P

theorem value_primitive (P : Polynomial k) (hP : defect P = 0) :
    comultiplication (A := k) (AdditiveGroupScheme.Ring k) (value P) =
      1 ⊗ₜ[k] value P + value P ⊗ₜ[k] 1 := by
  rw [value,← Polynomial.aeval_algHom_apply,ga_coordinate_primitive,
    additive_of_defect_zero P hP]
  have hr := Polynomial.aeval_algHom_apply
    (Algebra.TensorProduct.includeRight : AdditiveGroupScheme.Ring k →ₐ[k]
      AdditiveGroupScheme.Ring k ⊗[k] AdditiveGroupScheme.Ring k)
    (AdditiveGroupScheme.coordinate k) P
  have hl := Polynomial.aeval_algHom_apply
    (Algebra.TensorProduct.includeLeft : AdditiveGroupScheme.Ring k →ₐ[k]
      AdditiveGroupScheme.Ring k ⊗[k] AdditiveGroupScheme.Ring k)
    (AdditiveGroupScheme.coordinate k) P
  exact congrArg₂ (·+·) hr hl

/-- The additive polynomial map on the Ga Scheme. -/
def map (P : Polynomial k) : AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k :=
  AffinePrimitiveAdditiveMap.map (AdditiveGroupScheme.Ring k) (value P)

theorem map_group (P : Polynomial k) (hP : defect P = 0) : IsMonHom (map P) := by
  let : HopfAlgebra k (AdditiveGroupScheme.Ring k) := AffineHopf.hopf _
  exact AffinePrimitiveAdditiveMap.primitive_isMonHom _ _
    ((AffineHopf.primitive_iff _ _).mpr (value_primitive P hP))

/-- Positive degree makes the same quotient coordinate transcendental. -/
theorem value_transcendental (P : Polynomial k) (hP : P.Monic) (hd : 0 < P.natDegree) :
    Transcendental k (value P) := by
  let e := MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index
  have hc : e (AdditiveGroupScheme.coordinate k) = Polynomial.X := by
    erw [MvPolynomial.uniqueAlgEquiv_apply]
    simp [AdditiveGroupScheme.coordinate]
  have hi : Transcendental k (AdditiveGroupScheme.coordinate k) := by
    intro h
    obtain ⟨p,hp,hroot⟩ := h
    have hX : Transcendental k (Polynomial.X : Polynomial k) := Polynomial.transcendental_X k
    apply hX
    refine ⟨p,hp,?_⟩
    rw [← hc,Polynomial.aeval_algHom_apply,hroot,map_zero]
  exact hi.aeval P (Nat.ne_of_gt hd) (by rw [hP.leadingCoeff]; exact one_mem _)

/-- The additive polynomial group map is flat and scheme-surjective. -/
theorem map_flat_surjective (P : Polynomial k) (hP : P.Monic) (hd : 0 < P.natDegree)
    (ha : defect P = 0) : Flat (map P).left ∧ Surjective (map P).left := by
  let : IsMonHom (map P) := map_group P ha
  have hi : Function.Injective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k)
      (AdditiveGroupScheme.object k) (map P)) := by
    rw [map,AffinePrimitiveAdditiveMap.map,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
    exact (AffinePrimitiveAdditiveMap.coeff_injective _).comp
      (PrimitiveGaCoordinateInjection.injective _ _
        (transcendental_iff_injective.mp (value_transcendental P hP hd)))
  exact InjectiveSmoothTargetGroupFlat.flat_surjective (AdditiveGroupScheme.Ring k) (map P) hi
end LocalDensityMass.ClosedGaQuotientPolynomial

namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [Module.Finite k R] [GrpObj (affine (A := k) R)]
local instance quotientKernelGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]

/-- The defining polynomial has positive degree, forced by its counit. -/
theorem polynomial_degree_pos : 0 < (polynomial R j).natDegree := by
  by_contra hn
  have hd : (polynomial R j).natDegree = 0 := Nat.eq_zero_of_not_pos hn
  have hc := (polynomial_monic R j).coeff_natDegree
  rw [hd,ClosedGaQuotientPolynomial.constant_zero _ (epsilon R j) (epsilon_root R j)] at hc
  exact zero_ne_one hc

/-- Same finite whole subgroup supplies its faithfully flat Ga quotient map. -/
theorem quotient_flat_surjective :
    Flat (ClosedGaQuotientPolynomial.map (polynomial R j)).left ∧
    Surjective (ClosedGaQuotientPolynomial.map (polynomial R j)).left :=
  ClosedGaQuotientPolynomial.map_flat_surjective _ (polynomial_monic R j)
    (polynomial_degree_pos R j) (polynomial_defect_zero R j)

omit [Module.Finite k R] [GrpObj (affine (A := k) R)] [IsClosedImmersion j.left] [IsMonHom j] in
/-- Point values retain the polynomial equation on every Scheme. -/
theorem quotient_point_value (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ AdditiveGroupScheme.object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X
      (x ≫ ClosedGaQuotientPolynomial.map (polynomial R j))).toAdd =
      Polynomial.aeval (AdditiveGroupScheme.schemePointsMulEquiv k X x).toAdd (polynomial R j) := by
  rw [ClosedGaQuotientPolynomial.map,AffinePrimitiveAdditiveMap.point_value,
    ClosedGaQuotientPolynomial.value,← Polynomial.aeval_algHom_apply]
  rfl

/-- Whole polynomial roots have a unique regular lift to the subgroup. -/
theorem root_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ AdditiveGroupScheme.object k)
    (hx : Polynomial.aeval (AdditiveGroupScheme.schemePointsMulEquiv k X x).toAdd
      (polynomial R j) = 0) :
    ∃! w : X ⟶ affine (A := k) R, w ≫ j = x := by
  let v := (AdditiveGroupScheme.schemePointsMulEquiv k X x).toAdd
  have hroot : Polynomial.eval₂ (Algebra.ofId k (NaiveOrthogonal.globalRing X)).toRingHom v
      (polynomial R j) = 0 := hx
  let ψ : R →ₐ[k] NaiveOrthogonal.globalRing X :=
    (AdjoinRoot.liftAlgHom (polynomial R j) (Algebra.ofId k _) v hroot).comp
      (quotientEquiv R j).symm.toAlgHom
  let w := (NaiveOrthogonal.affineOverHomEquiv R X).symm ψ
  have hw : (NaiveOrthogonal.affineOverHomEquiv R X w) (generator R j) = v := by
    change ((NaiveOrthogonal.affineOverHomEquiv R X)
      ((NaiveOrthogonal.affineOverHomEquiv R X).symm ψ)) (generator R j) = v
    rw [Equiv.apply_symm_apply]
    change AdjoinRoot.liftAlgHom (polynomial R j) (Algebra.ofId k _) v hroot
      ((quotientEquiv R j).symm (generator R j)) = v
    rw [quotientEquiv_symm_generator]
    erw [AdjoinRoot.liftAlgHom_root]
  have ht : w ≫ j = x := by
    rw [← generator_map R j]
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    change (AdditiveGroupScheme.schemePointsMulEquiv k X
      (w ≫ AffinePrimitiveAdditiveMap.map R (generator R j))).toAdd =
      (AdditiveGroupScheme.schemePointsMulEquiv k X x).toAdd
    rw [AffinePrimitiveAdditiveMap.point_value]
    exact hw
  let : Mono j := Over.mono_of_mono_left _
  exact ⟨w,ht,fun z hz => (cancel_mono j).mp (hz.trans ht.symm)⟩

/-- Every Scheme sees exactly the whole subgroup as the quotient unit fibre. -/
theorem quotient_kernel_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ AdditiveGroupScheme.object k) :
    x ≫ ClosedGaQuotientPolynomial.map (polynomial R j) = 1 ↔
      ∃! w : X ⟶ affine (A := k) R, w ≫ j = x := by
  constructor
  · intro h
    apply root_lifts R j X x
    rw [← quotient_point_value R j X x,h,AdditiveGroupScheme.schemePoints_one]
  · rintro ⟨w,rfl,_⟩
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    change (AdditiveGroupScheme.schemePointsMulEquiv k X
      ((w ≫ j) ≫ ClosedGaQuotientPolynomial.map (polynomial R j))).toAdd =
      (AdditiveGroupScheme.schemePointsMulEquiv k X 1).toAdd
    rw [quotient_point_value,AdditiveGroupScheme.schemePoints_one]
    have hv : (AdditiveGroupScheme.schemePointsMulEquiv k X (w ≫ j)).toAdd =
        (NaiveOrthogonal.affineOverHomEquiv R X w) (generator R j) := by
      conv_lhs => rw [← generator_map R j]
      exact AffinePrimitiveAdditiveMap.point_value R (generator R j) X w
    rw [hv,Polynomial.aeval_algHom_apply]
    have hz := FiniteMonogenicCoordinate.root_equation (k := k) (generator R j)
    exact (congrArg (NaiveOrthogonal.affineOverHomEquiv R X w) hz).trans (map_zero _)
end LocalDensityMass.AffineFiniteAdditiveSubgroup

namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open AffineEtaleReduction
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left]

omit [IsClosedImmersion j.left] in
/-- The univariate coordinate map needs no finite-dimensionality premise. -/
theorem aeval_generator_eq : Polynomial.aeval (generator R j) =
    (coordinates (AdditiveGroupScheme.Ring k) j).comp
      (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm.toAlgHom := by
  apply Polynomial.algHom_ext
  simp only [Polynomial.aeval_X,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  have hx : (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm Polynomial.X =
      AdditiveGroupScheme.coordinate k := by
    apply (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).injective
    rw [AlgEquiv.apply_symm_apply]
    erw [MvPolynomial.uniqueAlgEquiv_apply]
    simp [AdditiveGroupScheme.coordinate]
  rw [hx]
  rfl

/-- The whole closed coordinate map generates the entire source ring. -/
theorem aeval_generator_surjective : Function.Surjective (Polynomial.aeval (generator R j) : Polynomial k →ₐ[k] R) := by
  rw [aeval_generator_eq]
  exact (FiniteFunctionGroup.closed_coordinates_surjective j).comp
    (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).symm.surjective

/-- Algebraicity of the coordinate makes the entire base ring finite. -/
theorem finite_of_coordinate_algebraic (h : IsAlgebraic k (generator R j)) : Module.Finite k R := by
  let B := Algebra.adjoin k ({generator R j} : Set R)
  let : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral h.isIntegral
  have hs : Function.Surjective (B.val : B →ₐ[k] R) := by
    intro r
    obtain ⟨p,hp⟩ := aeval_generator_surjective R j r
    refine ⟨⟨r,?_⟩,rfl⟩
    change r ∈ Algebra.adjoin k ({generator R j} : Set R)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,hp⟩
  exact Module.Finite.of_surjective B.val.toLinearMap hs

/-- A closed Ga subgroup is whole-finite or its inclusion is an Iso. -/
theorem finite_or_isIso : Module.Finite k R ∨ IsIso j := by
  classical
  by_cases h : IsAlgebraic k (generator R j)
  · exact Or.inl (finite_of_coordinate_algebraic R j h)
  · right
    have hi : Function.Injective (coordinates (AdditiveGroupScheme.Ring k) j) := by
      intro a b hab
      apply (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).injective
      apply (transcendental_iff_injective.mp h)
      have he := aeval_generator_eq R j
      have ha := AlgHom.congr_fun he ((MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index) a)
      have hb := AlgHom.congr_fun he ((MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index) b)
      simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at ha hb
      exact ha.trans (hab.trans hb.symm)
    let e : AdditiveGroupScheme.Ring k ≃ₐ[k] R := AlgEquiv.ofBijective
      (coordinates (AdditiveGroupScheme.Ring k) j) ⟨hi,FiniteFunctionGroup.closed_coordinates_surjective j⟩
    have he : IsIso (affineMap e.toAlgHom) := by
      refine ⟨⟨affineMap e.symm.toAlgHom,?_,?_⟩⟩
      · rw [← affineMap_comp]
        have hc : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k R := by ext r; simp
        rw [hc]
        apply Over.OverMorphism.ext
        exact Spec.map_id _
      · rw [← affineMap_comp]
        have hc : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k (AdditiveGroupScheme.Ring k) := by ext r; simp
        rw [hc]
        apply Over.OverMorphism.ext
        exact Spec.map_id _
    change IsIso (affineMap (coordinates (AdditiveGroupScheme.Ring k) j)) at he
    rwa [affineMap_coordinates] at he
end LocalDensityMass.AffineFiniteAdditiveSubgroup

namespace LocalDensityMass.WholeAdditiveQuotient
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
local instance wholeQuotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {N Q : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj Q]
  (j : N ⟶ AdditiveGroupScheme.object k) (q : AdditiveGroupScheme.object k ⟶ Q) [IsMonHom q]
  (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
    x ≫ q=1 ↔ ∃! w : X ⟶ N, w ≫ j=x)

omit [GrpObj N] [IsMonHom q] in
include hker in
/-- The all-Scheme whole kernel criterion supplies the pullback square. -/
theorem kernel_square [Mono j] : IsPullback j (toUnit N) q η[Q] := by
  have hw : j ≫ q=toUnit N ≫ η[Q] := by
    change j ≫ q=1
    exact (hker N j).mpr ⟨𝟙 N,Category.id_comp _,fun w hw => (cancel_mono j).mp (hw.trans (Category.id_comp j).symm)⟩
  have lift_exists (t : PullbackCone q η[Q]) : ∃! w : t.pt ⟶ N, w ≫ j=t.fst := by
    apply (hker t.pt t.fst).mp
    rw [t.condition]
    exact congrArg (fun a => a ≫ η[Q]) (Subsingleton.elim t.snd (toUnit t.pt))
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw (fun t => (lift_exists t).choose)
      (fun t => (lift_exists t).choose_spec.1) (fun _ => Subsingleton.elim _ _) ?_)
  intro t w hw hu
  exact (lift_exists t).choose_spec.2 w hw

variable [IsAffineHom q.left] [Flat q.left] [Surjective q.left]
omit [GrpObj N] in
include hker in
/-- The affine flat cover is the quotient for regular invariant maps into every Scheme. -/
theorem invariant_factor {Z : Over (NaiveOrthogonal.Base (A := k))}
    (f : AdditiveGroupScheme.object k ⟶ Z)
    (hi : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k)
      (n : X ⟶ N), (x*(n≫j))≫f=x≫f) : ∃! z : Q ⟶ Z, q≫z=f := by
  apply AffineCoverMorphismDescent.exists_unique_factor q f
  intro X a b hab
  have hk : (a⁻¹*b)≫q=1 := by rw [MonObj.mul_comp,GrpObj.inv_comp,hab,inv_mul_cancel]
  obtain ⟨n,hn,_⟩ := (hker X (a⁻¹*b)).mp hk
  have h := hi X a n
  rw [hn,mul_inv_cancel_left] at h
  exact h.symm

/-- Constructed quotient data. The defining subgroup and all tests stay whole. -/
def Exists (j : N ⟶ AdditiveGroupScheme.object k) : Prop :=
  ∃ (Q : Over (NaiveOrthogonal.Base (A := k))) (hQ : GrpObj Q)
    (q : AdditiveGroupScheme.object k ⟶ Q),
    letI := hQ
    IsMonHom q ∧ IsAffine Q.left ∧ Flat q.left ∧ Surjective q.left ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
      x≫q=1 ↔ ∃! w : X ⟶ N, w≫j=x) ∧
    IsPullback j (toUnit N) q η[Q] ∧
    (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (f : AdditiveGroupScheme.object k ⟶ Z),
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k)
        (n : X ⟶ N), (x*(n≫j))≫f=x≫f) → ∃! z : Q ⟶ Z, q≫z=f)
end LocalDensityMass.WholeAdditiveQuotient

namespace LocalDensityMass.AffineFiniteAdditiveSubgroup
open AffineEtaleReduction MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
local instance wholeClosedQuotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance wholeClosedQuotientGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]

/-- Every whole closed additive subgroup supplies its regular quotient.
The finite case uses its monic additive polynomial. The entire-Ga case is terminal. -/
theorem quotient_exists : WholeAdditiveQuotient.Exists j := by
  classical
  let : Mono j := Over.mono_of_mono_left _
  rcases finite_or_isIso R j with hfinite | hiso
  · let := hfinite
    let P := polynomial R j
    let q := ClosedGaQuotientPolynomial.map P
    let : IsMonHom q := ClosedGaQuotientPolynomial.map_group P (polynomial_defect_zero R j)
    obtain ⟨hf,hs⟩ := quotient_flat_surjective R j
    let := hf
    let := hs
    have hk := quotient_kernel_lifts R j
    exact ⟨AdditiveGroupScheme.object k,inferInstance,q,inferInstance,inferInstance,hf,hs,hk,
      WholeAdditiveQuotient.kernel_square j q hk,
      fun Z f hi => WholeAdditiveQuotient.invariant_factor j q hk f hi⟩
  · let := hiso
    let Q : Over (NaiveOrthogonal.Base (A := k)) := 𝟙_ _
    let q : AdditiveGroupScheme.object k ⟶ Q := toUnit _
    let : GrpObj Q := inferInstance
    let : IsAffine Q.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
    let : IsMonHom q := inferInstance
    let : Smooth (AdditiveGroupScheme.object k).hom := AdditiveGroupScheme.projection_smooth k
    have hf : Flat q.left := inferInstanceAs (Flat (AdditiveGroupScheme.object k).hom)
    have hs : Surjective q.left := by
      change Surjective (AdditiveGroupScheme.object k).hom
      have hu : η[AdditiveGroupScheme.object k].left ≫ (AdditiveGroupScheme.object k).hom =
          𝟙 (NaiveOrthogonal.Base (A := k)) := (η[AdditiveGroupScheme.object k]).w
      have : Surjective (η[AdditiveGroupScheme.object k].left ≫ (AdditiveGroupScheme.object k).hom) := by
        rw [hu]
        constructor
        intro x
        exact ⟨x,rfl⟩
      exact Surjective.of_comp η[AdditiveGroupScheme.object k].left _
    let := hf
    let := hs
    have hk (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k) :
        x≫q=1 ↔ ∃! w : X ⟶ affine (A := k) R, w≫j=x := by
      constructor
      · intro _
        refine ⟨x≫inv j,by simp,?_⟩
        intro w hw
        apply (cancel_mono j).mp
        simp [hw]
      · intro _
        exact Subsingleton.elim _ _
    exact ⟨Q,inferInstance,q,inferInstance,inferInstance,hf,hs,hk,
      WholeAdditiveQuotient.kernel_square j q hk,
      fun Z f hi => WholeAdditiveQuotient.invariant_factor j q hk f hi⟩
end LocalDensityMass.AffineFiniteAdditiveSubgroup

namespace LocalDensityMass.WholeAdditiveQuotient
open AffineEtaleReduction MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
local instance closedSchemeQuotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance closedSchemeQuotientGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [IsAffine N.left]
  (j : N ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]

/-- The whole affine subgroup, without a coordinate or finiteness certificate,
supplies its regular additive quotient and its whole kernel and invariant UP. -/
theorem of_closed : Exists j := by
  let R := NaiveOrthogonal.globalRing N
  let e := ComponentAffine.globalIso N
  let : GrpObj (affine (A := k) R) := AffineFieldFlat.coordinateGroup N
  let : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  let : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom _
  let j' : affine (A := k) R ⟶ AdditiveGroupScheme.object k := e.inv≫j
  let : IsMonHom j' := inferInstanceAs (IsMonHom (e.inv≫j))
  let : IsClosedImmersion j'.left := inferInstanceAs (IsClosedImmersion (e.inv.left≫j.left))
  obtain ⟨Q,hQ,q,hq,hQa,hf,hs,hk,hpb,hup⟩ := AffineFiniteAdditiveSubgroup.quotient_exists R j'
  let := hQ
  let := hq
  let := hQa
  let := hf
  let := hs
  let : Mono j := Over.mono_of_mono_left _
  have hk' (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k) :
      x≫q=1 ↔ ∃! w : X ⟶ N, w≫j=x := by
    constructor
    · intro hx
      obtain ⟨w,hw,_⟩ := (hk X x).mp hx
      refine ⟨w≫e.inv,?_,fun z hz => (cancel_mono j).mp (hz.trans ?_)⟩
      · exact (Category.assoc _ _ _).trans hw
      · exact ((Category.assoc _ _ _).trans hw).symm
    · rintro ⟨w,rfl,_⟩
      apply (hk X (w≫j)).mpr
      refine ⟨w≫e.hom,?_,?_⟩
      · simp [j']
      · intro z hz
        let : Mono j' := Over.mono_of_mono_left _
        apply (cancel_mono j').mp
        simpa [j'] using hz
  exact ⟨Q,hQ,q,hq,hQa,hf,hs,hk',kernel_square j q hk',
    fun Z f hi => invariant_factor j q hk' f hi⟩
end LocalDensityMass.WholeAdditiveQuotient

namespace LocalDensityMass.TriangularLeadingQuotient
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance quotientLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance quotientLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance quotientLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance quotientLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance quotientLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance quotientLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance quotientLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance quotientLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance quotientLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance quotientLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance quotientIntersectionStageGroup : GrpObj (J).object := (J).group
local instance quotientIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance quotientIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance quotientIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs

/-- EXACT whole selected-layer conclusion,including labels,closed Ga coordinates and the regular action. -/
def LastLayer (δ : Fin N → Fin N → (D ⟶ Unitriangular.glObject k 1)) : Prop :=
    (𝟙 (GroupSchemeKernel.object q) : GroupSchemeKernel.object q ⟶ GroupSchemeKernel.object q) ≠ 1 →
       ∃ (i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f N).length)
      (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)}),
      Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩) ∧
      ¬Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩=Unitriangular.Preimage.LeadingGlobal.stage f d (a::cs) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩=Unitriangular.Preimage.LeadingGlobal.stage f d cs ∧
      (letI := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
       let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
       letI := Jlast.group
       let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
       IsMonHom χ ∧ Mono χ ∧ IsClosedImmersion χ.left ∧
       Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) Jlast.object χ) ∧
       (∃ e : (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
         Polynomial k →ₐ[k] NaiveOrthogonal.globalRing Jlast.object).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing Jlast.object,
         ∀ p : Polynomial k, e (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p) ∧
       TriangularLeadingAction.Descends q b c ρ ht f hf d cs ∧
       ScalarLinearGa.EquivariantAction q (δ a.val.1 a.val.2) χ
         (TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs) ∧
       WholeAdditiveQuotient.Exists χ)

/-- The exact labelled layer supplies its whole additive quotient internally. -/
theorem of_linear (δ : Fin N → Fin N → (D ⟶ Unitriangular.glObject k 1))
    (h : TriangularLeadingLinear.LastLayer q b c ρ ht f hf δ) :
    LastLayer q b c ρ ht f hf δ := by
  intro hK
  obtain ⟨i,hi,d,cs,a,hA,hB,heA,heB,hcoordinate⟩ := h hK
  refine ⟨i,hi,d,cs,a,hA,hB,heA,heB,?_⟩
  let := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
  let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
  let := Jlast.group
  let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
  obtain ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,hlinear⟩ := hcoordinate
  let : IsMonHom χ := hχ
  let : IsClosedImmersion χ.left := hclosed
  let : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
  let : IsAffine Jlast.object.left := isAffine_of_isAffineHom χ.left
  exact ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,hlinear,WholeAdditiveQuotient.of_closed χ⟩
end LocalDensityMass.TriangularLeadingQuotient
