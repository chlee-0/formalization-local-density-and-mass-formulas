import LocalDensityMass.Foundations.HopfAlgebras.ComoduleImageLine
import LocalDensityMass.Foundations.FlagVarieties.CommutativeRepresentationFlag

/-! Commutativity of the representation IMAGE gives a whole
character line. The ambient group need not be commutative. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation (affine (A := k) R) b)
  (hc : ∀ (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ affine (A := k) R),
    Commute (operators _ b r T p) (operators _ b r T q))

include hc

/-- The universal pair gives symmetry on each representation coefficient. -/
theorem image_nativeEntry_tensor_comm (i j : Fin n) :
    (∑ t, nativeEntry R b r i t ⊗ₜ[k] nativeEntry R b r t j) =
      ∑ t, nativeEntry R b r t j ⊗ₜ[k] nativeEntry R b r i t := by
  let T := R ⊗[k] R
  let p : affine (A := k) T ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) T ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have h := congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange T)) (hc T p q).eq
  have hm (z : affine (A := k) T ⟶ affine (A := k) R) :
      (LinearMap.toMatrixAlgEquiv (b.baseChange T)) (operators _ b r T z) = forward _ b r T z := by
    change (LinearMap.toMatrixAlgEquiv (b.baseChange T))
      ((LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm (forward _ b r T z)) = _
    exact AlgEquiv.apply_symm_apply _ _
  rw [map_mul,map_mul,hm p,hm q] at h
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) T => M i j) h
  simp only [Matrix.mul_apply,p,q,nativeEntry_evaluate] at hij
  change (∑ t, (nativeEntry R b r i t ⊗ₜ[k] (1 : R)) * (1 ⊗ₜ[k] nativeEntry R b r t j)) =
    ∑ t, ((1 : R) ⊗ₜ[k] nativeEntry R b r i t) * (nativeEntry R b r t j ⊗ₜ[k] 1) at hij
  dsimp [T] at hij
  simpa only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one] using hij

/-- Only the representation coefficients have symmetric comultiplication. -/
theorem image_nativeEntry_comul (i j : Fin n) :
    TensorProduct.comm k R R (comultiplication (A := k) R (nativeEntry R b r i j)) =
      comultiplication (A := k) R (nativeEntry R b r i j) := by
  rw [nativeEntry_comul]
  simpa only [map_sum,TensorProduct.comm_tmul] using (image_nativeEntry_tensor_comm R b r hc i j).symm

/-- Entire iterated coaction is symmetric on its two coefficient factors. -/
theorem image_nativeCoaction_symmetry (v : V) :
    TensorProduct.map LinearMap.id (TensorProduct.comm k R R).toLinearMap
      (TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap (nativeCoaction R b r v)) =
      TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap (nativeCoaction R b r v) := by
  have h : (TensorProduct.map LinearMap.id (TensorProduct.comm k R R).toLinearMap).comp
      ((TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap).comp (nativeCoaction R b r)) =
      (TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap).comp (nativeCoaction R b r) := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply,nativeCoaction_basis,map_sum,TensorProduct.map_tmul,
      LinearMap.id_apply,AlgHom.toLinearMap_apply,LinearEquiv.coe_coe,image_nativeEntry_comul R b r hc]
  exact LinearMap.congr_fun h v

omit hc

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
local instance imageCoordinateGroup : GrpObj (affine (A := k) (coordinateRing E)) :=
  AffineFieldFlat.coordinateGroup E
variable (s : Representation E b)
  (hE : ∀ (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ E),Commute (operators E b s T p) (operators E b s T q))

include hE

/-- Both Gamma--Spec comparisons retain image commutativity. -/
theorem image_gamma_operators_commute (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ affine (A := k) (coordinateRing E)) :
    Commute (operators _ b (gammaPullbackRepresentation E b s) T p)
      (operators _ b (gammaPullbackRepresentation E b s) T q) := by
  rw [gammaPullbackRepresentation_operators,gammaPullbackRepresentation_operators]
  exact hE T _ _

/-- The whole iterated coaction, without coordinate cocommutativity. -/
theorem image_coaction_symmetry (v : V) :
    TensorProduct.map LinearMap.id (TensorProduct.comm k (coordinateRing E) (coordinateRing E)).toLinearMap
      (TensorProduct.map LinearMap.id (comultiplication (A := k) (coordinateRing E)).toLinearMap (coaction E b s v)) =
      TensorProduct.map LinearMap.id (comultiplication (A := k) (coordinateRing E)).toLinearMap (coaction E b s v) := by
  have h := image_nativeCoaction_symmetry (coordinateRing E) b (gammaPullbackRepresentation E b s)
    (image_gamma_operators_commute b E s hE) v
  rwa [gammaPullbackRepresentation_coaction] at h

/-- All dual-functional operators commute. The coalgebra may not. -/
theorem image_dual_actions_commute (φ ψ : coordinateRing E →ₗ[k] k) :
    Commute (CocommutativeComodule.action (coaction E b s) φ)
      (CocommutativeComodule.action (coaction E b s) ψ) := by
  have hco := nativeCoaction_coassoc (coordinateRing E) b (gammaPullbackRepresentation E b s)
  rw [gammaPullbackRepresentation_coaction] at hco
  exact ComoduleImage.actions_commute _ _ hco (image_coaction_symmetry b E s hE) φ ψ

/-- Common vector and whole group-like coefficient are outputs. -/
theorem image_exists_character_line [IsAlgClosed k] [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing E,v ≠ 0 ∧ coaction E b s v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing E) a = 1 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  have hco := nativeCoaction_coassoc (coordinateRing E) b (gammaPullbackRepresentation E b s)
  have hcu := nativeCoaction_counit (coordinateRing E) b (gammaPullbackRepresentation E b s)
  rw [gammaPullbackRepresentation_coaction] at hco hcu
  exact ComoduleImage.exists_character_line _ _ hco (image_coaction_symmetry b E s hE) _ hcu
/-- The same output line retains equations over every scalar algebra. -/
theorem image_exists_all_scalar_line [IsAlgClosed k] [Nontrivial V] :
    ∃ v : V, ∃ a : coordinateRing E,v ≠ 0 ∧ coaction E b s v = v ⊗ₜ[k] a ∧
      comultiplication (A := k) (coordinateRing E) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing E) a = 1 ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (p : affine (A := k) T ⟶ E) (c : T),operators E b s T p (c ⊗ₜ[k] v) =
          (c * coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a) ⊗ₜ[k] v := by
  obtain ⟨v,a,hv,ha,hd,he⟩ := image_exists_character_line b E s hE
  exact ⟨v,a,hv,ha,hd,he,pure_coaction_evaluate E b s v a ha⟩

/-- The simple representation of a commutative IMAGE has dimension1. -/
theorem image_simple_finrank [IsAlgClosed k] [Nontrivial V]
    (hsimple : ∀ S : Submodule k V,CoactionInvariants.Stable (coaction E b s) S → S = ⊥ ∨ S = ⊤) :
    Module.finrank k V = 1 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨v,a,hv,ha,_,_⟩ := image_exists_character_line b E s hE
  have hbot : CoactionInvariants.Stable (coaction E b s) (⊥ : Submodule k V) := by
    intro x hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact Submodule.zero_mem _
  obtain ⟨W,hW⟩ := CoactionInvariants.character_enlarge (coaction E b s) ⊥ hbot v
    (by simpa only [Submodule.mem_bot] using hv) a (by rw [ha];rfl)
  rcases hsimple W hW.2.2.1 with he | he
  · exact False.elim (hW.1.ne he.symm)
  · have hdim := hW.2.1
    rw [he] at hdim
    simpa only [finrank_top,finrank_bot,zero_add] using hdim
end LocalDensityMass.SchemeLinear
