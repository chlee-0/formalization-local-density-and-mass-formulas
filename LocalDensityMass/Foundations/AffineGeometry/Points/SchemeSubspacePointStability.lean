import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SchemeSubspaceClosedLifts
import LocalDensityMass.Foundations.HopfAlgebras.CocommutativeComoduleLine
import LocalDensityMass.Foundations.HopfAlgebras.CoactionStableQuotientBasic

/-! Reduced coordinate detection turns point stability into
whole ideal vanishing and coaction stability. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b) (W : Submodule k V)

/-- All-field-point stability kills whole I on a reduced finite-type G. -/
theorem subspaceIdeal_eq_bot_of_field_stability [IsAlgClosed k]
    [Algebra.FiniteType k (coordinateRing G)] [_root_.IsReduced (coordinateRing G)]
    (h : ∀ p : affine (A := k) k ⟶ G, W.map (fieldAction G b r p).toLinearMap = W) :
    subspaceIdeal G b r W = ⊥ := by
  apply bot_unique
  intro x hx
  apply Ideal.mem_bot.mpr
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k) x
  intro ε
  let p := affineMap ε ≫ (ComponentAffine.globalIso G).inv
  have hp := (subspaceIdeal_field_map_iff G b r W p).mpr (h p) hx
  have he : coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom) = ε := by
    simp only [p,Category.assoc,Iso.inv_hom_id,Category.comp_id,coordinates_affineMap]
  change coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom) x = 0 at hp
  rwa [he] at hp

/-- Whole ideal vanishing retains every receiver,including zero/nonreduced. -/
theorem all_scalar_annihilators_of_ideal_eq_bot (hI : subspaceIdeal G b r W = ⊥)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    ∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0 := by
  apply (subspaceIdeal_le_ker_iff G b r W T p).mp
  rw [hI]
  exact bot_le

/-- Quotient contractions identify whole coaction stability. -/
theorem coaction_stable_of_ideal_eq_bot (hI : subspaceIdeal G b r W = ⊥) :
    CoactionInvariants.Stable (coaction G b r) W := by
  intro v hv
  change TensorProduct.map W.mkQ LinearMap.id (coaction G b r v) = 0
  apply (TensorProduct.comm k (V ⧸ W) (coordinateRing G)).injective
  rw [map_zero]
  apply CocommutativeComodule.tensor_eq_zero
  intro ψ
  let φ : W.dualAnnihilator := ⟨ψ.comp W.mkQ,by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    simp only [LinearMap.comp_apply,show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]⟩
  have hz := all_scalar_annihilators_of_ideal_eq_bot G b r W hI
    (coordinateRing G) (universalPoint G) false ⟨v,hv⟩ φ
  have he (z : coordinateRing G ⊗[k] V) :
      slice ψ ((TensorProduct.comm k (V ⧸ W) (coordinateRing G))
        (TensorProduct.map W.mkQ LinearMap.id ((TensorProduct.comm k (coordinateRing G) V) z))) =
      slice (ψ.comp W.mkQ) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.comm_tmul,TensorProduct.map_tmul,
        LinearMap.id_apply,slice_tmul,LinearMap.comp_apply]
  change slice ψ ((TensorProduct.comm k (V ⧸ W) (coordinateRing G))
    (TensorProduct.map W.mkQ LinearMap.id ((TensorProduct.comm k (coordinateRing G) V)
      (operators G b r (coordinateRing G) (universalPoint G) (1 ⊗ₜ[k] v))))) = 0
  rw [he]
  exact hz
end LocalDensityMass.SchemeLinear
