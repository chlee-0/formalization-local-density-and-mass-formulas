import LocalDensityMass.Foundations.AffineGeometry.Morphisms.LocalizedGenericEmbedding
import LocalDensityMass.Foundations.CommutativeAlgebra.GenericPolynomialRelations

/-! The principal chart localization and its polynomial coefficient
maps retain both old scalar maps and the entire generic evaluation square. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalizedPolynomialCoordinates
variable (B : Type*) [CommRing B] [IsDomain B]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]

/-- Scalar map from the principal localization to the same fraction field. -/
def scalarMap (a : B) (ha : a ≠ 0) : Localization.Away a →ₐ[B] F :=
  DilatationLocalization.awayPoint B B a _ (Algebra.ofId B F)
    (by change IsUnit (algebraMap B F a)
        apply isUnit_iff_ne_zero.mpr
        simpa only [map_zero] using (IsFractionRing.injective B F).ne ha)

omit [IsDomain B] in
@[simp] theorem scalarMap_coefficient (a : B) (ha : a ≠ 0) (b : B) :
    scalarMap B F a ha (algebraMap B (Localization.Away a) b) = algebraMap B F b :=
  DilatationLocalization.awayPoint_apply _ _ _ _ _ _ _

/-- Every fraction in the principal scalar localization is faithfully retained. -/
theorem scalarMap_injective (a : B) (ha : a ≠ 0) : Function.Injective (scalarMap B F a ha) := by
  have hz : ∀ z : Localization.Away a, scalarMap B F a ha z = 0 → z = 0 := by
    intro z he
    obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers a) z
    have ht := congrArg (scalarMap B F a ha) (IsLocalization.mk'_spec (Localization.Away a) r s)
    rw [map_mul,he,zero_mul,scalarMap_coefficient] at ht
    have hr : r = 0 := (IsFractionRing.injective B F) (by simpa using ht.symm)
    subst r
    simp
  intro z w hzw
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,hzw,sub_self]

omit [IsDomain B] in
/-- A true cleared fraction coefficient has a preimage in this same localization. -/
theorem coefficient_lift (a : B) (ha : a ≠ 0) (x : F)
    (hx : ∃ b : B, algebraMap B F b = a • x) :
    ∃ z : Localization.Away a, scalarMap B F a ha z = x := by
  obtain ⟨b,hb⟩ := hx
  let s : Submonoid.powers a := ⟨a,⟨1,by simp⟩⟩
  refine ⟨IsLocalization.mk' (Localization.Away a) b s,?_⟩
  have ht := congrArg (scalarMap B F a ha) (IsLocalization.mk'_spec (Localization.Away a) b s)
  rw [map_mul,scalarMap_coefficient,scalarMap_coefficient,hb,Algebra.smul_def] at ht
  apply mul_right_cancel₀ (show algebraMap B F a ≠ 0 by
    simpa only [map_zero] using (IsFractionRing.injective B F).ne ha)
  simpa only [s,mul_comm] using ht

variable {σ : Type*}
omit [IsDomain B] in
/-- ALL coefficients of a true finite polynomial lift, with the entire polynomial map equality. -/
theorem polynomial_lift (a : B) (ha : a ≠ 0) (p : MvPolynomial σ F)
    (hp : ∀ d, ∃ b : B, algebraMap B F b = a • p.coeff d) :
    ∃ q : MvPolynomial σ (Localization.Away a),
      MvPolynomial.map (scalarMap B F a ha).toRingHom q = p := by
  classical
  choose c hc using fun d => coefficient_lift B F a ha (p.coeff d) (hp d)
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d (c d),?_⟩
  simp only [map_sum,MvPolynomial.map_monomial]
  change (∑ d ∈ p.support, MvPolynomial.monomial d (scalarMap B F a ha (c d))) = p
  simpa only [hc] using MvPolynomial.support_sum_monomial_coeff p

variable (R : Type*) [CommRing R] [Algebra B R]
/-- True map between the base and entire source-coordinate principal localizations. -/
def coordinateMap (a : B) : Localization.Away a →ₐ[B] Localization.Away (algebraMap B R a) :=
  DilatationLocalization.awayPoint B B a _ (Algebra.ofId B _)
    (by change IsUnit (algebraMap B (Localization.Away (algebraMap B R a)) a)
        rw [IsScalarTower.algebraMap_apply B R (Localization.Away (algebraMap B R a))]
        exact IsLocalization.Away.algebraMap_isUnit (algebraMap B R a))

omit [IsDomain B] in
@[simp] theorem coordinateMap_coefficient (a : B) (b : B) :
    coordinateMap B R a (algebraMap B (Localization.Away a) b) =
      algebraMap B (Localization.Away (algebraMap B R a)) b :=
  DilatationLocalization.awayPoint_apply _ _ _ _ _ _ _

omit [IsDomain B] in
/-- Entire principal-localization scalar square, not just its coefficients. -/
theorem scalar_square (a : B) (ha : a ≠ 0) (z : Localization.Away a) :
    UniformGenericTorsion.localizedMap B F R a ha (coordinateMap B R a z) =
      algebraMap F (F ⊗[B] R) (scalarMap B F a ha z) := by
  have hh : (UniformGenericTorsion.localizedMap B F R a ha).toRingHom.comp
      (coordinateMap B R a).toRingHom =
      (algebraMap F (F ⊗[B] R)).comp (scalarMap B F a ha).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext b
    change UniformGenericTorsion.localizedMap B F R a ha
        (coordinateMap B R a (algebraMap B (Localization.Away a) b)) =
      algebraMap F (F ⊗[B] R) (scalarMap B F a ha (algebraMap B (Localization.Away a) b))
    rw [coordinateMap_coefficient,scalarMap_coefficient]
    rw [IsScalarTower.algebraMap_apply B R (Localization.Away (algebraMap B R a)),
      UniformGenericTorsion.localizedMap_coefficient,(FlatClosure.genericMap B F R).commutes,
      IsScalarTower.algebraMap_apply B F (F ⊗[B] R)]
  exact congrArg (fun h : Localization.Away a →+* F ⊗[B] R => h z) hh

/-- Receiving polynomial evaluation on the entire old preimage localization. -/
def eval (a : B) (v : σ → R) : MvPolynomial σ (Localization.Away a) →+*
    Localization.Away (algebraMap B R a) :=
  MvPolynomial.eval₂Hom (coordinateMap B R a).toRingHom
    (fun i => algebraMap R (Localization.Away (algebraMap B R a)) (v i))

omit [IsDomain B] in
/-- Variable value of the localized receiving evaluation. -/
@[simp] theorem eval_X (a : B) (v : σ → R) (i : σ) :
    eval B R a v (MvPolynomial.X i) =
      algebraMap R (Localization.Away (algebraMap B R a)) (v i) :=
  MvPolynomial.eval₂_X _ _ i

omit [IsDomain B] in
/-- Coefficient value of the localized receiving evaluation. -/
@[simp] theorem eval_C (a : B) (v : σ → R) (z : Localization.Away a) :
    eval B R a v (MvPolynomial.C z) = coordinateMap B R a z :=
  MvPolynomial.eval₂_C _ _ z

omit [IsDomain B] in
/-- The entire polynomial evaluation square retains every coefficient and old variable. -/
theorem evaluation_square (a : B) (ha : a ≠ 0) (v : σ → R)
    (p : MvPolynomial σ (Localization.Away a)) :
    UniformGenericTorsion.localizedMap B F R a ha (eval B R a v p) =
      GenericPolynomialRelations.genericEval B R F v
        (MvPolynomial.map (scalarMap B F a ha).toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
      simp only [eval_C,MvPolynomial.map_C,GenericPolynomialRelations.genericEval_scalar]
      exact scalar_square B F R a ha z
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.map_X,hp,GenericPolynomialRelations.genericEval_variable,
        eval_X,UniformGenericTorsion.localizedMap_coefficient]
      rfl
end LocalDensityMass.LocalizedPolynomialCoordinates
