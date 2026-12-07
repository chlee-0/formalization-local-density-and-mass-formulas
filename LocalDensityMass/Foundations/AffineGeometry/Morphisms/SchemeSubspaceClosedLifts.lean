import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SchemeSubspaceClosed

/-! Every scalar test factors through closed coefficient scheme. -/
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

/-- Same entire ideal is equivalent to an point lift. -/
theorem subspaceClosed_lift_iff (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) :
    (∃ q : affine (A := k) T ⟶ subspaceClosedObject G b r W,
      q ≫ subspaceClosedInclusion G b r W = p) ↔
    subspaceIdeal G b r W ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom := by
  let I := subspaceIdeal G b r W
  let R := coordinateRing G
  let f := coordinates R (p ≫ (ComponentAffine.globalIso G).hom)
  let π := Ideal.Quotient.mkₐ k I
  constructor
  · rintro ⟨q,hq⟩
    let ψ := coordinates (R ⧸ I) q
    have hc : f = ψ.comp π := by
      change coordinates R (p ≫ (ComponentAffine.globalIso G).hom) = _
      rw [← hq,subspaceClosedInclusion]
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      rw [← affineMap_coordinates (R ⧸ I) q,← affineMap_comp,coordinates_affineMap]
    intro x hx
    change f x = 0
    rw [hc,AlgHom.comp_apply]
    have hz : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hz,map_zero]
  · intro hf
    let ψ := Ideal.Quotient.liftₐ I f (fun x hx => hf hx)
    have hc : ψ.comp π = f := by ext x; rfl
    refine ⟨affineMap ψ,?_⟩
    rw [subspaceClosedInclusion,← Category.assoc,← affineMap_comp,hc]
    exact point_universal G T p

/-- Every commutative receiver retains both entire forward/inverse equations. -/
theorem subspaceClosed_lift_iff_coefficients (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) :
    (∃ q : affine (A := k) T ⟶ subspaceClosedObject G b r W,
      q ≫ subspaceClosedInclusion G b r W = p) ↔
    ∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0 :=
  (subspaceClosed_lift_iff G b r W T p).trans (subspaceIdeal_le_ker_iff G b r W T p)
end LocalDensityMass.SchemeLinear
