import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction
import LocalDensityMass.Foundations.Representations.RationalQuotientRepresentation
import LocalDensityMass.Foundations.Representations.FiniteCoordinateRepresentation

/-! Whole Gamma coaction flags are transported to the same coordinate coaction. No finite type or scalar unipotence certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (r : Representation (affine (A := k) R) b)

local instance nativeFlagAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The Gamma-Spec coordinate evaluation at the identity map. -/
def nativeFlagCoordinates : coordinateRing (affine (A := k) R) →ₐ[k] R :=
  coordinates (coordinateRing (affine (A := k) R))
    ((𝟙 (affine (A := k) R)) ≫ (ComponentAffine.globalIso (affine (A := k) R)).hom)

/-- Entire Gamma coaction gives the same coaction through its coordinates. -/
theorem nativeFlag_triangle (v : V) :
    TensorProduct.map LinearMap.id (nativeFlagCoordinates (k := k) R).toLinearMap
      (coaction (affine (A := k) R) b r v) = nativeCoaction R b r v := by
  apply (TensorProduct.comm k V R).injective
  have h := coaction_evaluate (affine (A := k) R) b r (𝟙 _) v
  have hn := nativeCoaction_evaluate R b r (AlgHom.id k R) v
  have hi : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [hi] at hn
  simpa only [nativeFlagCoordinates,AlgHom.toLinearMap_id,TensorProduct.map_id,
    LinearMap.id_apply] using h.trans hn.symm

/-- The unit triangle transports the whole coaction defect. -/
theorem nativeFlag_defect (v : V) :
    TensorProduct.map LinearMap.id (nativeFlagCoordinates (k := k) R).toLinearMap
      (CoactionInvariants.defect (coaction (affine (A := k) R) b r) v) =
      CoactionInvariants.defect (nativeCoaction R b r) v := by
  simp only [CoactionInvariants.defect,LinearMap.sub_apply,map_sub,nativeFlag_triangle,
    CoactionInvariants.trivial,LinearMap.flip_apply,TensorProduct.mk_apply,
    TensorProduct.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply,map_one]

/-- Every prefix quotient commutes with the coordinate triangle. -/
theorem nativeFlag_projection (S : Submodule k V)
    (z : V ⊗[k] coordinateRing (affine (A := k) R)) :
    TensorProduct.map S.mkQ LinearMap.id
      (TensorProduct.map LinearMap.id (nativeFlagCoordinates (k := k) R).toLinearMap z) =
      TensorProduct.map LinearMap.id (nativeFlagCoordinates (k := k) R).toLinearMap
        (TensorProduct.map S.mkQ LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v t => rfl

/-- Rational scheme unipotence constructs adapted coaction coordinates. -/
theorem adapted_basis (hR : IsUnipotent (affine (A := k) R)) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k V, ∀ j : Fin N,
      TensorProduct.map (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ c i = x}).mkQ
        LinearMap.id (CoactionInvariants.defect (nativeCoaction R b r) (c j)) = 0 := by
  obtain ⟨N,c,hc⟩ := unipotent_adapted_basis (affine (A := k) R) b r hR
  refine ⟨N,c,?_⟩
  intro j
  rw [← nativeFlag_defect,nativeFlag_projection,hc,map_zero]

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.FiniteCoordinateRepresentation
open AffineEtaleReduction AffineFiniteCoalgebraCore
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)

local instance nativeFiniteFlagAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The constructed representation retains the entire finite coaction. -/
theorem nativeCoaction_eq :
    SchemeLinear.nativeCoaction R (basis (k := k) R s) (representation R s) =
      coaction (k := k) R s := by
  apply LinearMap.ext
  intro v
  apply (TensorProduct.comm k (carrier (k := k) R s) R).injective
  have h := SchemeLinear.nativeCoaction_evaluate R (basis (k := k) R s)
    (representation R s) (AlgHom.id k R) v
  rw [operators_eq] at h
  simp only [coordinates_affineMap,AlgHom.toLinearMap_id,TensorProduct.map_id,
    LinearMap.id_apply,LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at h
  change TensorProduct.comm k (carrier (k := k) R s) R
    (SchemeLinear.nativeCoaction R (basis (k := k) R s) (representation R s) v) =
    TensorProduct.comm k (carrier (k := k) R s) R (coaction (k := k) R s v) at h
  exact h

/-- Every finite family chooses its adapted basis, without finite type. -/
theorem adapted_basis
    (hR : SchemeLinear.IsUnipotent (affine (A := k) R)) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (carrier (k := k) R s), ∀ j : Fin N,
      TensorProduct.map (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ c i = x}).mkQ
        LinearMap.id (CoactionInvariants.defect (coaction (k := k) R s) (c j)) = 0 := by
  obtain ⟨N,c,hc⟩ := SchemeLinear.adapted_basis R (basis (k := k) R s)
    (representation R s) hR
  rw [nativeCoaction_eq] at hc
  exact ⟨N,c,hc⟩

end LocalDensityMass.FiniteCoordinateRepresentation
