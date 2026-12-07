import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangFieldTestsCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroup

/-! Point kernels and field tests; complete scalar coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.KernelPoint
universe u
attribute [local instance] Over.cartesianMonoidalCategory

/-- A whole commuting group square identifies the identity kernels. -/
def equivalence {G H G' H' : Type u} [Group G] [Group H] [Group G'] [Group H']
    (f : G →* H) (g : G' →* H') (e : G ≃* G') (t : H ≃* H')
    (h : ∀ p, g (e p) = t (f p)) : f.ker ≃* g.ker where
  toFun p := ⟨e p.val, by change g (e p.val) = 1; rw [h, p.property, map_one]⟩
  invFun p := ⟨e.symm p.val, by
    apply t.injective
    rw [← h, e.apply_symm_apply, p.property, map_one]⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv p := Subtype.ext (e.apply_symm_apply p.val)
  map_mul' p q := Subtype.ext (e.map_mul p.val q.val)

section Field
variable {k : Type u} [Field k] (E : Type u) [Field E] [Algebra k E]
variable (B : Type u) [CommRing B] [Algebra k B]
variable [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance fieldRight : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldGroup : GrpObj (AffineEtaleReduction.affine (A := E) (B ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B E





/-- Scalar point automorphism on the same base-field test scheme. -/
def fieldActor (σ : E ≃ₐ[k] E) : MulAut
    (AffineEtaleReduction.affine (A := k) E ⟶ AffineEtaleReduction.affine (A := k) B) :=
  ScalarFiber.preIsoPoints _ (ComponentAffine.algebraIso σ)

/-- Entire scalar point action retains every coordinate. -/
theorem fieldActor_coordinates (σ : E ≃ₐ[k] E)
    (p : AffineEtaleReduction.affine (A := k) E ⟶ AffineEtaleReduction.affine (A := k) B) :
    AffineEtaleReduction.coordinates B (fieldActor E B σ p) =
      σ.toAlgHom.comp (AffineEtaleReduction.coordinates B p) :=
  AffineEtaleReduction.coordinates_comp B σ.toAlgHom p
end Field

/-- Whole Lang maps commute under a genuine equivariant group equivalence. -/
theorem lang_equiv {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    (a : MulAut G) (b : MulAut H) (h : ∀ x, e (a x) = b (e x)) (x : G) :
    e (x⁻¹ * a x) = (e x)⁻¹ * b (e x) := by rw [map_mul, map_inv, h]

/-- Surjectivity transfers only for the same entire Lang map. -/
theorem lang_surjective_iff {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    (a : MulAut G) (b : MulAut H) (h : ∀ x, e (a x) = b (e x)) :
    Function.Surjective (fun x => x⁻¹ * a x) ↔ Function.Surjective (fun x => x⁻¹ * b x) := by
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := hs (e.symm y)
    refine ⟨e x, ?_⟩
    change x⁻¹ * a x = e.symm y at hx
    change (e x)⁻¹ * b (e x) = y
    rw [← lang_equiv e a b h, hx, e.apply_symm_apply]
  · intro hs x
    obtain ⟨y,hy⟩ := hs (e x)
    refine ⟨e.symm y, e.injective ?_⟩
    change y⁻¹ * b y = e x at hy
    change e ((e.symm y)⁻¹ * a (e.symm y)) = e x
    rw [lang_equiv e a b h, e.apply_symm_apply, hy]
end LocalDensityMass.KernelPoint
