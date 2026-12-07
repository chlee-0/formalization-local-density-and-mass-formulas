import LocalDensityMass.Foundations.Representations.AdditiveQuotientEquivariance

/-! Whole subgroup equivariance supplies the scalar tensor-root equation.
The monic polynomial and its possibly nonradical ideal are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
universe u
namespace LocalDensityMass.AdditiveQuotientScalarBinding
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance bindingGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance bindingGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (B : Type u) [CommRing B] [Algebra k B]

/-- The GL1 map has a unit in its affine coordinate ring. -/
def scalarUnit (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1) : Bˣ :=
  RepresentationProjectiveCharts.scalarArrayEquiv B
    (NaiveOrthogonal.represented 0 (coordinates (NaiveOrthogonal.Ring (0 : Matrix (Fin 1) (Fin 1) k)) δ))

/-- Its unit retains every global receiver, without point-density arguments. -/
theorem scalarUnit_value (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ affine (A := k) B) :
    (RepresentationProjectiveCharts.scalarUnitEquiv X (g≫δ)).val =
      NaiveOrthogonal.affineOverHomEquiv B X g (scalarUnit B δ).val := by
  conv_lhs => rw [← affineMap_coordinates (NaiveOrthogonal.Ring (0 : Matrix (Fin 1) (Fin 1) k)) δ]
  change (NaiveOrthogonal.represented 0 (NaiveOrthogonal.affineOverHomEquiv _ X
    (g≫affineMap (coordinates _ δ)))).matrix 0 0 = _
  rw [ComponentAffine.coordinates_spec_comp,NaiveOrthogonal.represented_natural]
  rfl

variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1)
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  (α : affine (A := k) B ⊗ affine (A := k) R ⟶ affine (A := k) R)
  (he : α≫j=(𝟙 _ ⊗ₘ j)≫ScalarLinearGa.action δ)

include he in
/-- The universal whole tensor test converts equivariance into coefficient vanishing. -/
theorem tensor_vanishing (P : Polynomial k)
    (hp : Polynomial.aeval (coordinates (AdditiveGroupScheme.Ring k) j
      (AdditiveGroupScheme.coordinate k)) P=0) :
    Polynomial.aeval ((scalarUnit B δ).val ⊗ₜ[k]
      (coordinates (AdditiveGroupScheme.Ring k) j (AdditiveGroupScheme.coordinate k))) P=0 := by
  let T := B ⊗[k] R
  let p : affine (A := k) T ⟶ affine (A := k) B := affineMap Algebra.TensorProduct.includeLeft
  let n : affine (A := k) T ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  let a := coordinates (AdditiveGroupScheme.Ring k) j (AdditiveGroupScheme.coordinate k)
  have hz (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ affine (A := k) R) :
      Polynomial.aeval (CharacterIntersectionIdeals.value (x≫j)) P=0 := by
    rw [← AffinePrimitiveAdditiveMap.map_coordinate R j]
    rw [show CharacterIntersectionIdeals.value (x≫AffinePrimitiveAdditiveMap.map R a)=
      NaiveOrthogonal.affineOverHomEquiv R X x a from AffinePrimitiveAdditiveMap.point_value R a X x]
    rw [Polynomial.aeval_algHom_apply,hp,map_zero]
  have h := hz (affine (A := k) T) (lift p n≫α)
  rw [ScalarLinearGa.equivariance_tests δ j α he,ScalarLinearGa.action_value,
    scalarUnit_value] at h
  rw [← AffinePrimitiveAdditiveMap.map_coordinate R j] at h
  rw [show CharacterIntersectionIdeals.value (n≫AffinePrimitiveAdditiveMap.map R a)=
    NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T) n a
      from AffinePrimitiveAdditiveMap.point_value R a _ n] at h
  change Polynomial.aeval
    ((NaiveOrthogonal.affineOverHomEquiv B (affine (A := k) T)
      (affineMap Algebra.TensorProduct.includeLeft)) (scalarUnit B δ).val *
      (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
      (affineMap Algebra.TensorProduct.includeRight)) a) P=0 at h
  rw [AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap,
    AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap] at h
  let γ := NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  change γ (Polynomial.aeval ((scalarUnit B δ).val ⊗ₜ[k] a) P)=γ 0
  rw [← Polynomial.aeval_algHom_apply,map_zero]
  change Polynomial.aeval (γ ((scalarUnit B δ).val ⊗ₜ[k] 1) * γ (1 ⊗ₜ[k] a)) P=0 at h
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at h
  exact h

variable [Module.Finite k R] [IsClosedImmersion j.left] [IsMonHom j]

include he in
/-- The same finite whole subgroup supplies the scalar root equation internally. -/
theorem tensor_root :
    Polynomial.aeval ((algebraMap B (B ⊗[k] AdjoinRoot (AffineFiniteAdditiveSubgroup.polynomial R j))
      (scalarUnit B δ).val) * (1 ⊗ₜ[k] AdjoinRoot.root (AffineFiniteAdditiveSubgroup.polynomial R j)))
      ((AffineFiniteAdditiveSubgroup.polynomial R j).map (algebraMap k B))=0 := by
  let P := AffineFiniteAdditiveSubgroup.polynomial R j
  let e := AffineFiniteAdditiveSubgroup.quotientEquiv R j
  have hp : Polynomial.aeval (AffineFiniteAdditiveSubgroup.generator R j) P=0 := by
    have h := AdjoinRoot.aeval_algHom_eq_zero P e.toAlgHom
    change Polynomial.aeval (AffineFiniteAdditiveSubgroup.quotientEquiv R j (AdjoinRoot.root P)) P=0 at h
    rw [AffineFiniteAdditiveSubgroup.quotientEquiv_root] at h
    exact h
  have h := tensor_vanishing B R δ j α he P hp
  let θ : B ⊗[k] R →ₐ[k] B ⊗[k] AdjoinRoot P :=
    Algebra.TensorProduct.map (AlgHom.id k B) e.symm.toAlgHom
  have ht := congrArg θ h
  rw [map_zero,← Polynomial.aeval_algHom_apply,Algebra.TensorProduct.map_tmul] at ht
  change Polynomial.aeval ((scalarUnit B δ).val ⊗ₜ[k] e.symm
    (AffineFiniteAdditiveSubgroup.generator R j)) P=0 at ht
  rw [AffineFiniteAdditiveSubgroup.quotientEquiv_symm_generator] at ht
  rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq k B _).symm]
  simpa only [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul,Algebra.algebraMap_self,RingHom.id_apply] using ht

include he in
/-- Whole equivariance identifies the explicit finite quotient weight. -/
theorem polynomial_covariance :
    ((AffineFiniteAdditiveSubgroup.polynomial R j).map (algebraMap k B)).comp
      (Polynomial.C (scalarUnit B δ).val * Polynomial.X)=
    Polynomial.C ((scalarUnit B δ).val^(AffineFiniteAdditiveSubgroup.polynomial R j).natDegree) *
      (AffineFiniteAdditiveSubgroup.polynomial R j).map (algebraMap k B) :=
  AdditiveQuotientEquivariance.scalar_polynomial B _
    (AffineFiniteAdditiveSubgroup.polynomial_monic R j) (scalarUnit B δ)
    (tensor_root B R δ j α he)

include he in
/-- Every Scheme receiver retains the exact power of the scalar character. -/
theorem covariance_values (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ affine (A := k) B) (x : NaiveOrthogonal.globalRing X) :
    Polynomial.aeval ((RepresentationProjectiveCharts.scalarUnitEquiv X (g≫δ)).val*x)
      (AffineFiniteAdditiveSubgroup.polynomial R j)=
    (RepresentationProjectiveCharts.scalarUnitEquiv X (g≫δ)).val^
      (AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
      Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j) := by
  let φ := NaiveOrthogonal.affineOverHomEquiv B X g
  have hm : φ.toRingHom.comp (algebraMap k B)=algebraMap k (NaiveOrthogonal.globalRing X) := φ.comp_algebraMap
  have h := congrArg (Polynomial.eval₂RingHom φ.toRingHom x) (polynomial_covariance B R δ j α he)
  change Polynomial.eval₂ φ.toRingHom x
    (((AffineFiniteAdditiveSubgroup.polynomial R j).map (algebraMap k B)).comp
      (Polynomial.C (scalarUnit B δ).val * Polynomial.X))=
    Polynomial.eval₂ φ.toRingHom x
      (Polynomial.C ((scalarUnit B δ).val^(AffineFiniteAdditiveSubgroup.polynomial R j).natDegree) *
        (AffineFiniteAdditiveSubgroup.polynomial R j).map (algebraMap k B)) at h
  rw [scalarUnit_value]
  change Polynomial.eval₂ (algebraMap k (NaiveOrthogonal.globalRing X))
    (φ.toRingHom (scalarUnit B δ).val*x) (AffineFiniteAdditiveSubgroup.polynomial R j)=
    φ.toRingHom (scalarUnit B δ).val^(AffineFiniteAdditiveSubgroup.polynomial R j).natDegree *
      Polynomial.eval₂ (algebraMap k (NaiveOrthogonal.globalRing X)) x (AffineFiniteAdditiveSubgroup.polynomial R j)
  simpa only [Polynomial.eval₂_comp,Polynomial.eval₂_mul,
    Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_map,Polynomial.eval₂_pow,hm,map_pow,
    Polynomial.aeval_def] using h

end LocalDensityMass.AdditiveQuotientScalarBinding

namespace LocalDensityMass.ScalarLinearGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance weightGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable {D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D]
  (δ : D ⟶ Unitriangular.glObject k 1) [IsMonHom δ]

/-- Every natural power of the character is a regular character. -/
theorem power_group (m : ℕ) : IsMonHom (δ^m) := by
  have hp (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) :
      (g*h)≫δ^m=(g≫δ^m)*(h≫δ^m) := by
    apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
    simp only [MonObj.comp_pow,MonObj.mul_comp,map_pow,map_mul]
    exact mul_pow _ _ _
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  calc
    μ[D] ≫ δ^m=(fst D D≫δ^m)*(snd D D≫δ^m) := by
      rw [MonObj.mul_eq_mul]
      exact hp _ _ _
    _ = (δ^m ⊗ₘ δ^m)≫μ[Unitriangular.glObject k 1] := by
      symm
      rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]
end LocalDensityMass.ScalarLinearGa

namespace LocalDensityMass.AdditiveQuotientScalarBinding
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance bindingTriangleGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance bindingTriangleGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (B : Type u) [CommRing B] [Algebra k B] [GrpObj (affine (A := k) B)]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  [Module.Finite k R]
  (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1) [IsMonHom δ]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
  [IsClosedImmersion j.left] [IsMonHom j]
  (α : affine (A := k) B ⊗ affine (A := k) R ⟶ affine (A := k) R)
  (he : α≫j=(𝟙 _ ⊗ₘ j)≫ScalarLinearGa.action δ)

omit [GrpObj (affine (A := k) B)] [IsMonHom δ] in
include he in
/-- The same polynomial quotient is equivariant for the powered character. -/
theorem quotient_triangle :
    (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j))≫
      ScalarLinearGa.action (δ^(AffineFiniteAdditiveSubgroup.polynomial R j).natDegree)=
    ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j) := by
  let X := affine (A := k) B ⊗ AdditiveGroupScheme.object k
  let P := AffineFiniteAdditiveSubgroup.polynomial R j
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  change CharacterIntersectionIdeals.value (_≫ScalarLinearGa.action (δ^P.natDegree))=
    CharacterIntersectionIdeals.value (ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map P)
  have ht : (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map P)=
    lift (fst _ _) (snd _ _≫ClosedGaQuotientPolynomial.map P) := rfl
  rw [ht,ScalarLinearGa.action_value]
  rw [show CharacterIntersectionIdeals.value (ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map P)=
    Polynomial.aeval (CharacterIntersectionIdeals.value (ScalarLinearGa.action δ)) P
      from AffineFiniteAdditiveSubgroup.quotient_point_value R j X (ScalarLinearGa.action δ)]
  rw [show ScalarLinearGa.action δ=lift (fst _ _) (snd _ _)≫ScalarLinearGa.action δ by rw [lift_fst_snd,Category.id_comp],
    ScalarLinearGa.action_value,MonObj.comp_pow,map_pow,Units.val_pow_eq_pow_val]
  rw [show CharacterIntersectionIdeals.value (snd _ _≫ClosedGaQuotientPolynomial.map P)=
    Polynomial.aeval (CharacterIntersectionIdeals.value (snd _ _)) P
      from AffineFiniteAdditiveSubgroup.quotient_point_value R j X (snd _ _)]
  exact (covariance_values B R δ j α he X (fst _ _) (CharacterIntersectionIdeals.value (snd _ _))).symm
end LocalDensityMass.AdditiveQuotientScalarBinding

namespace LocalDensityMass.AdditiveQuotientScalarBinding
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance identifiedGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance identifiedGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance identifiedGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable (B : Type u) [CommRing B] [Algebra k B] [GrpObj (affine (A := k) B)]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)] [Module.Finite k R]
  (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1) [IsMonHom δ]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  (α : affine (A := k) B ⊗ affine (A := k) R ⟶ affine (A := k) R)
  (he : α≫j=(𝟙 _ ⊗ₘ j)≫ScalarLinearGa.action δ)
omit [GrpObj (affine (A := k) B)] [IsMonHom δ] in
include he in
/-- The flat quotient cover identifies ANY descended action with the explicit weight. -/
theorem action_identified (β : affine (A := k) B ⊗ AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k)
    (hβ : (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j))≫β=
      ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j)) :
    β=ScalarLinearGa.action (δ^(AffineFiniteAdditiveSubgroup.polynomial R j).natDegree) := by
  let : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec _))
  let : IsAffine (affine (A := k) B ⊗ AdditiveGroupScheme.object k).left :=
    AffineKernelCharacterDefectDescent.product_affine _ _
  obtain ⟨hf,hs⟩ := AffineFiniteAdditiveSubgroup.quotient_flat_surjective R j
  let := hf;let := hs
  obtain ⟨hf',hs'⟩ := AffineFaithfulFlatReflection.tensor_cover (𝟙 (affine (A := k) B))
    (ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j))
    inferInstance inferInstance inferInstance inferInstance
  let := hf';let := hs'
  apply AffineCoverMorphismDescent.hom_ext
    (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j))
  exact hβ.trans (quotient_triangle B R δ j α he).symm
end LocalDensityMass.AdditiveQuotientScalarBinding

namespace LocalDensityMass.WholeAdditiveQuotient
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance comparisonGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance comparisonGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable {N Q Q' : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj Q] [GrpObj Q']
  [IsAffine Q.left] [IsAffine Q'.left]
  (j : N ⟶ AdditiveGroupScheme.object k) [Mono j] [IsMonHom j]
  (q : AdditiveGroupScheme.object k ⟶ Q) [IsMonHom q] [Flat q.left] [Surjective q.left]
  (q' : AdditiveGroupScheme.object k ⟶ Q') [IsMonHom q'] [Flat q'.left] [Surjective q'.left]
  (hk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
    x≫q=1 ↔ ∃! n : X ⟶ N,n≫j=x)
  (hk' : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
    x≫q'=1 ↔ ∃! n : X ⟶ N,n≫j=x)

include hk hk' in
/-- Two whole quotients retain both projection triangles under a group Iso. -/
theorem comparison : ∃ e : Q ≅ Q',IsMonHom e.hom ∧ IsMonHom e.inv ∧ q≫e.hom=q' ∧ q'≫e.inv=q := by
  have hn : j≫q=1 := (hk N j).mpr ⟨𝟙 _,by simp,fun n hn => (cancel_mono j).mp (by simpa using hn)⟩
  have hn' : j≫q'=1 := (hk' N j).mpr ⟨𝟙 _,by simp,fun n hn => (cancel_mono j).mp (by simpa using hn)⟩
  obtain ⟨a,ha,_⟩ := AffineGroupQuotientDescent.exists_unique_group_factor q
    (AffineFaithfulFlatReflection.cover_coordinates q inferInstance inferInstance) q' j (kernel_square j q hk) hn'
  obtain ⟨b,hb,_⟩ := AffineGroupQuotientDescent.exists_unique_group_factor q'
    (AffineFaithfulFlatReflection.cover_coordinates q' inferInstance inferInstance) q j (kernel_square j q' hk') hn
  have hab : a≫b=𝟙 Q := by
    apply AffineCoverMorphismDescent.hom_ext q
    rw [← Category.assoc,ha.2,hb.2,Category.comp_id]
  have hba : b≫a=𝟙 Q' := by
    apply AffineCoverMorphismDescent.hom_ext q'
    rw [← Category.assoc,hb.2,ha.2,Category.comp_id]
  exact ⟨⟨a,b,hab,hba⟩,ha.1,hb.1,ha.2,hb.2⟩
end LocalDensityMass.WholeAdditiveQuotient

namespace LocalDensityMass.WholeAdditiveQuotientAction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance comparisonActionGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance comparisonActionGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance comparisonActionGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable {D Q Q' : Over (NaiveOrthogonal.Base (A := k))}
  [IsAffine D.left] [IsAffine Q.left] [IsAffine Q'.left]
  (δ : D ⟶ Unitriangular.glObject k 1)
  (q : AdditiveGroupScheme.object k ⟶ Q) [Flat q.left] [Surjective q.left]
  (q' : AdditiveGroupScheme.object k ⟶ Q') (e : Q ≅ Q') (he : q≫e.hom=q')
  (β : D ⊗ Q ⟶ Q) (γ : D ⊗ Q' ⟶ Q')
  (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
  (hγ : (𝟙 D ⊗ₘ q')≫γ=ScalarLinearGa.action δ≫q')

include he hβ hγ in
/-- The preserved OLD quotient action is equivariant under its comparison Iso. -/
theorem comparison_equivariant : β≫e.hom=(𝟙 D ⊗ₘ e.hom)≫γ := by
  let : IsAffine (D ⊗ AdditiveGroupScheme.object k).left := AffineKernelCharacterDefectDescent.product_affine _ _
  let : IsAffine (D ⊗ Q).left := AffineKernelCharacterDefectDescent.product_affine _ _
  obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover (𝟙 D) q
    inferInstance inferInstance inferInstance inferInstance
  let := hf;let := hs
  apply AffineCoverMorphismDescent.hom_ext (𝟙 D ⊗ₘ q)
  rw [← Category.assoc,hβ,Category.assoc,he,← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id,he,hγ]
end LocalDensityMass.WholeAdditiveQuotientAction

namespace LocalDensityMass.ClosedGaScalarQuotient
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance scalarQuotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance scalarQuotientGL : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (B : Type u) [CommRing B] [Algebra k B]
  {N : Over (NaiveOrthogonal.Base (A := k))} [IsAffine N.left]

/-- The action on the whole subgroup is transported through its Gamma-Spec Iso. -/
def coordinateAction (α : affine (A := k) B ⊗ N ⟶ N) :
    affine (A := k) B ⊗ affine (A := k) (NaiveOrthogonal.globalRing N) ⟶
      affine (A := k) (NaiveOrthogonal.globalRing N) :=
  (𝟙 _ ⊗ₘ (ComponentAffine.globalIso N).inv)≫α≫(ComponentAffine.globalIso N).hom

/-- The closed Ga triangle is retained under the coordinate transport. -/
theorem coordinate_equivariance (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1)
    (j : N ⟶ AdditiveGroupScheme.object k) (α : affine (A := k) B ⊗ N ⟶ N)
    (he : α≫j=(𝟙 _ ⊗ₘ j)≫ScalarLinearGa.action δ) :
    coordinateAction B α≫((ComponentAffine.globalIso N).inv≫j)=
      (𝟙 _ ⊗ₘ ((ComponentAffine.globalIso N).inv≫j))≫ScalarLinearGa.action δ := by
  simp only [coordinateAction,Category.assoc,Iso.hom_inv_id_assoc]
  rw [he,← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id]

variable [GrpObj (affine (A := k) B)] [GrpObj N]
  (δ : affine (A := k) B ⟶ Unitriangular.glObject k 1)
  (j : N ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
local instance scalarQuotientCoordinates : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing N)) :=
  AffineFieldFlat.coordinateGroup N
local instance scalarQuotientGlobalHom : IsMonHom (ComponentAffine.globalIso N).hom := CategoryTheory.isMonHom_ofIso _
local instance scalarQuotientGlobalInv : IsMonHom (ComponentAffine.globalIso N).inv := CategoryTheory.instIsMonHomInvOfHom _
local instance scalarQuotientCoordinateClosed : IsClosedImmersion ((ComponentAffine.globalIso N).inv≫j).left :=
  inferInstanceAs (IsClosedImmersion ((ComponentAffine.globalIso N).inv.left≫j.left))
local instance scalarQuotientCoordinateHom : IsMonHom ((ComponentAffine.globalIso N).inv≫j) := inferInstance

/-- Constructed finite/entire dichotomy. The finite polynomial is the whole defining polynomial. -/
def Exists : Prop :=
  IsIso j ∨ ∃ hfinite : Module.Finite k (NaiveOrthogonal.globalRing N),
    letI := hfinite
    let j' := (ComponentAffine.globalIso N).inv≫j
    let P := AffineFiniteAdditiveSubgroup.polynomial (NaiveOrthogonal.globalRing N) j'
    P.Monic ∧ 0<P.natDegree ∧ ClosedGaQuotientPolynomial.defect P=0 ∧
    Polynomial.aeval ((algebraMap B (B ⊗[k] AdjoinRoot P) (AdditiveQuotientScalarBinding.scalarUnit B δ).val)*
      (1 ⊗ₜ[k] AdjoinRoot.root P)) (P.map (algebraMap k B))=0 ∧
    (P.map (algebraMap k B)).comp (Polynomial.C (AdditiveQuotientScalarBinding.scalarUnit B δ).val*Polynomial.X)=
      Polynomial.C ((AdditiveQuotientScalarBinding.scalarUnit B δ).val^P.natDegree)*P.map (algebraMap k B) ∧
    IsMonHom (δ^P.natDegree) ∧
    (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map P)≫ScalarLinearGa.action (δ^P.natDegree)=
      ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map P ∧
    Flat (ClosedGaQuotientPolynomial.map P).left ∧ Surjective (ClosedGaQuotientPolynomial.map P).left ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
      x≫ClosedGaQuotientPolynomial.map P=1 ↔ ∃! n : X ⟶ N,n≫j=x) ∧
    (∀ β : affine (A := k) B ⊗ AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k,
      (𝟙 (affine (A := k) B) ⊗ₘ ClosedGaQuotientPolynomial.map P)≫β=
        ScalarLinearGa.action δ≫ClosedGaQuotientPolynomial.map P → β=ScalarLinearGa.action (δ^P.natDegree))

variable [IsMonHom δ]
/-- Whole equivariance supplies the exact finite quotient weight internally; the entire case stays terminal. -/
theorem of_equivariant (α : affine (A := k) B ⊗ N ⟶ N)
    (he : α≫j=(𝟙 _ ⊗ₘ j)≫ScalarLinearGa.action δ) : Exists B δ j := by
  let R := NaiveOrthogonal.globalRing N
  let e := ComponentAffine.globalIso N
  let j' : affine (A := k) R ⟶ AdditiveGroupScheme.object k := e.inv≫j
  rcases AffineFiniteAdditiveSubgroup.finite_or_isIso R j' with hfinite | hiso
  · right
    refine ⟨hfinite,?_⟩
    let := hfinite
    let P := AffineFiniteAdditiveSubgroup.polynomial R j'
    let α' := coordinateAction B α
    have he' := coordinate_equivariance B δ j α he
    obtain ⟨hf,hs⟩ := AffineFiniteAdditiveSubgroup.quotient_flat_surjective R j'
    have hk (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k) :
        x≫ClosedGaQuotientPolynomial.map P=1 ↔ ∃! n : X ⟶ N,n≫j=x := by
      constructor
      · intro hx
        obtain ⟨n,hn,_⟩ := (AffineFiniteAdditiveSubgroup.quotient_kernel_lifts R j' X x).mp hx
        refine ⟨n≫e.inv,(Category.assoc _ _ _).trans hn,?_⟩
        intro n' hn'
        let : Mono j := Over.mono_of_mono_left _
        exact (cancel_mono j).mp (hn'.trans ((Category.assoc _ _ _).trans hn).symm)
      · rintro ⟨n,rfl,_⟩
        apply (AffineFiniteAdditiveSubgroup.quotient_kernel_lifts R j' X (n≫j)).mpr
        refine ⟨n≫e.hom,?_,?_⟩
        · simp [j']
        · intro z hz
          let : Mono j' := Over.mono_of_mono_left _
          apply (cancel_mono j').mp
          simpa [j'] using hz
    exact ⟨AffineFiniteAdditiveSubgroup.polynomial_monic R j',
      AffineFiniteAdditiveSubgroup.polynomial_degree_pos R j',AffineFiniteAdditiveSubgroup.polynomial_defect_zero R j',
      AdditiveQuotientScalarBinding.tensor_root B R δ j' α' he',
      AdditiveQuotientScalarBinding.polynomial_covariance B R δ j' α' he',
      ScalarLinearGa.power_group δ P.natDegree,
      AdditiveQuotientScalarBinding.quotient_triangle B R δ j' α' he',hf,hs,hk,
      AdditiveQuotientScalarBinding.action_identified B R δ j' α' he'⟩
  · left
    let := hiso
    have heq : j=e.hom≫j' := by simp [j']
    rw [heq]
    infer_instance

/-- Weight on the same retained quotient and action,through a whole group comparison. -/
def Compatible {Q : Over (NaiveOrthogonal.Base (A := k))} [GrpObj Q]
    (q : AdditiveGroupScheme.object k ⟶ Q) (β : affine (A := k) B ⊗ Q ⟶ Q) : Prop :=
  IsIso j ∨ ∃ hfinite : Module.Finite k (NaiveOrthogonal.globalRing N),
    letI := hfinite
    let j' := (ComponentAffine.globalIso N).inv≫j
    let P := AffineFiniteAdditiveSubgroup.polynomial (NaiveOrthogonal.globalRing N) j'
    ∃ e : Q ≅ AdditiveGroupScheme.object k,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      q≫e.hom=ClosedGaQuotientPolynomial.map P ∧ ClosedGaQuotientPolynomial.map P≫e.inv=q ∧
      β≫e.hom=(𝟙 (affine (A := k) B) ⊗ₘ e.hom)≫ScalarLinearGa.action (δ^P.natDegree)

/-- The OLD existential quotient witness keeps all clauses and gains its weighted comparison. -/
def Preserves : Prop :=
  ∃ (Q : Over (NaiveOrthogonal.Base (A := k))) (hQ : GrpObj Q)
    (q : AdditiveGroupScheme.object k ⟶ Q),
    letI := hQ
    IsMonHom q ∧ IsAffine Q.left ∧ Flat q.left ∧ Surjective q.left ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
      x≫q=1 ↔ ∃! w : X ⟶ N,w≫j=x) ∧
    IsPullback j (toUnit N) q η[Q] ∧
    (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (f : AdditiveGroupScheme.object k ⟶ Z),
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k)
        (n : X ⟶ N),(x*(n≫j))≫f=x≫f) → ∃! z : Q ⟶ Z,q≫z=f) ∧
    WholeAdditiveQuotientAction.Action δ q ∧
    (∀ β : affine (A := k) B ⊗ Q ⟶ Q,
      (𝟙 (affine (A := k) B) ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q → Compatible B δ j q β)

/-- The old quotient/action witness is retained, with both projection triangles and equivariance. -/
theorem preserve (hw : Exists B δ j) (h : WholeAdditiveQuotientAction.Exists δ j) : Preserves B δ j := by
  obtain ⟨Q,hQ,q,hq,hQa,hf,hs,hk,hpb,hup,hact⟩ := h
  let := hQ;let := hq;let := hQa;let := hf;let := hs
  let : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec _))
  let : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
  let : Mono j := Over.mono_of_mono_left _
  refine ⟨Q,hQ,q,hq,hQa,hf,hs,hk,hpb,hup,hact,?_⟩
  intro β hβ
  rcases hw with hiso | ⟨hfinite,hw⟩
  · exact Or.inl hiso
  · right
    refine ⟨hfinite,?_⟩
    let := hfinite
    let j' := (ComponentAffine.globalIso N).inv≫j
    let P := AffineFiniteAdditiveSubgroup.polynomial (NaiveOrthogonal.globalRing N) j'
    obtain ⟨hP,hd,hdef,hroot,hcov,hpow,htri,hfP,hsP,hkP,hunique⟩ := hw
    let : IsMonHom (ClosedGaQuotientPolynomial.map P) := ClosedGaQuotientPolynomial.map_group P hdef
    let := hfP;let := hsP
    obtain ⟨e,heh,hei,het,heit⟩ := WholeAdditiveQuotient.comparison j q
      (ClosedGaQuotientPolynomial.map P) hk hkP
    exact ⟨e,heh,hei,het,heit,WholeAdditiveQuotientAction.comparison_equivariant δ q
      (ClosedGaQuotientPolynomial.map P) e het β (ScalarLinearGa.action (δ^P.natDegree)) hβ htri⟩
end LocalDensityMass.ClosedGaScalarQuotient

namespace LocalDensityMass.TriangularLeadingQuotientWeight
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance quotientWeightLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance quotientWeightLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance quotientWeightLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance quotientWeightLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance quotientWeightLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance quotientWeightLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance quotientWeightLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance quotientWeightLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance quotientWeightLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance quotientWeightLeadingScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance quotientWeightLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance quotientWeightLeadingGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance quotientWeightIntersectionStageGroup : GrpObj (J).object := (J).group
local instance quotientWeightIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance quotientWeightIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance quotientWeightIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs

/-- EXACT whole selected-layer conclusion,including labels,closed Ga coordinates and the regular action. -/
def LastLayer (δ : Fin N → Fin N → (AffineEtaleReduction.affine (A := k) B ⟶ Unitriangular.glObject k 1)) : Prop :=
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
       WholeAdditiveQuotient.Exists χ ∧
       WholeAdditiveQuotientAction.Exists (δ a.val.1 a.val.2) χ ∧
       (∃ haff : IsAffine Jlast.object.left, ∃ hclosed : IsClosedImmersion χ.left,
        ∃ hhom : IsMonHom χ,
        letI := haff
        letI := hclosed
        letI := hhom
        ClosedGaScalarQuotient.Exists B (δ a.val.1 a.val.2) χ ∧
        ClosedGaScalarQuotient.Preserves B (δ a.val.1 a.val.2) χ))

/-- The same labelled closed layer supplies its explicit finite quotient weight internally. -/
theorem of_action (δ : Fin N → Fin N → (AffineEtaleReduction.affine (A := k) B ⟶ Unitriangular.glObject k 1))
    (h : TriangularLeadingQuotientAction.LastLayer q b c ρ ht f hf δ) :
    LastLayer q b c ρ ht f hf δ := by
  intro hK
  obtain ⟨i,hi,d,cs,a,hA,hB,heA,heB,hcoordinate⟩ := h hK
  refine ⟨i,hi,d,cs,a,hA,hB,heA,heB,?_⟩
  let := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
  let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
  let := Jlast.group
  let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
  obtain ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,hlinear,hquot,hquotact⟩ := hcoordinate
  let : IsMonHom χ := hχ
  let : IsClosedImmersion χ.left := hclosed
  let : IsAffine Jlast.object.left := isAffine_of_isAffineHom χ.left
  obtain ⟨hδ,α,htri,h1,hm,htests,hunique,he,hadd,hi⟩ := hlinear
  let : IsMonHom (δ a.val.1 a.val.2) := hδ
  have hw := ClosedGaScalarQuotient.of_equivariant B (δ a.val.1 a.val.2) χ α he
  exact ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,
    ⟨hδ,α,htri,h1,hm,htests,hunique,he,hadd,hi⟩,hquot,hquotact,
    inferInstance,hclosed,hχ,hw,ClosedGaScalarQuotient.preserve B (δ a.val.1 a.val.2) χ hw hquotact⟩
end LocalDensityMass.TriangularLeadingQuotientWeight
