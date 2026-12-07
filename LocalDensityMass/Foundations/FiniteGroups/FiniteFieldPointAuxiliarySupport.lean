import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointSupportCore

/-! One finite coefficient field supports an entire affine point and
an auxiliary scalar; injective scalar change preserves exact point orders. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFieldPointSupport
variable {k : Type u} [Field k] [Fintype k]
  (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- The tensor presentation includes every old coefficient and the auxiliary
scalar in ONE finite field, with both exact comparison values. -/
theorem finite_field_factor_with_element (f : R →ₐ[k] K) (z : K) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra k E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[k] K, Function.Injective j ∧ ∃ q : R →ₐ[k] E, ∃ w : E,
        j.comp q = f ∧ (∀ r : R, j (q r) = f r) ∧ j w = z := by
  let T := R ⊗[k] MvPolynomial Unit k
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k R) (inferInstance : Algebra.FiniteType R T)
  let h : T →ₐ[k] K := Algebra.TensorProduct.lift (R := k) (S := k) f (MvPolynomial.aeval (fun _ : Unit => z))
    (fun _ _ => Commute.all _ _)
  obtain ⟨E,hE,hF,hA,hs⟩ := finite_field_factor T h
  letI := hE
  letI := hF
  letI := hA
  obtain ⟨j,hj,q,hq,hv⟩ := hs
  let v : R →ₐ[k] E := q.comp Algebra.TensorProduct.includeLeft
  let w : E := q (Algebra.TensorProduct.includeRight (MvPolynomial.X () : MvPolynomial Unit k))
  have hr (r : R) : j (v r) = f r := by
    have hh := hv (r ⊗ₜ[k] (1 : MvPolynomial Unit k))
    change j (v r) = _ at hh
    change j (v r) = (Algebra.TensorProduct.lift f (MvPolynomial.aeval (fun _ : Unit => z))
      (fun _ _ => Commute.all _ _)) (r ⊗ₜ[k] (1 : MvPolynomial Unit k)) at hh
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one] at hh
    exact hh
  refine ⟨E,hE,hF,hA,j,hj,v,w,AlgHom.ext hr,hr,?_⟩
  have hh := hv ((1 : R) ⊗ₜ[k] (MvPolynomial.X () : MvPolynomial Unit k))
  change j w = (Algebra.TensorProduct.lift f (MvPolynomial.aeval (fun _ : Unit => z))
    (fun _ _ => Commute.all _ _)) ((1 : R) ⊗ₜ[k] (MvPolynomial.X () : MvPolynomial Unit k)) at hh
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul,MvPolynomial.aeval_X] at hh
  exact hh
end LocalDensityMass.FiniteFieldPointSupport

namespace LocalDensityMass.AffineFiniteFieldPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left]

omit [Fintype k] in
/-- Full Gamma coordinates reflect equality under every injective scalar map. -/
theorem precompose_injective [GrpObj G] {T U : Type u} [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] (j : T →ₐ[k] U) (hj : Function.Injective j) :
    Function.Injective (precompose G j) := by
  intro p q h
  let R := NaiveOrthogonal.globalRing G
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  apply (AffineEtaleReduction.coordinatesEquiv R).injective
  apply AlgHom.ext
  intro r
  change AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom) r =
    AffineEtaleReduction.coordinates R (q ≫ (ComponentAffine.globalIso G).hom) r
  apply hj
  have hc := congrArg (fun t => AffineEtaleReduction.coordinates R
    (t ≫ (ComponentAffine.globalIso G).hom) r) h
  simpa only [precompose,MonoidHom.coe_mk,OneHom.coe_mk,Category.assoc,
    AffineEtaleReduction.coordinates_comp,AlgHom.comp_apply] using hc

omit [Fintype k] in
/-- Scalar injection preserves the EXACT point order, not only finite order. -/
theorem precompose_orderOf [GrpObj G] {T U : Type u} [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] (j : T →ₐ[k] U) (hj : Function.Injective j)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ G) :
    orderOf (AffineEtaleReduction.affineMap j ≫ p) = orderOf p :=
  orderOf_injective (precompose G j) (precompose_injective G j hj) p

variable [LocallyOfFiniteType G.hom] {K : Type u} [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]

/-- ONE finite field carries the whole old scheme point and auxiliary scalar,
retaining ALL Gamma values and the true scalar-point square. -/
theorem factor_with_element (p : AffineEtaleReduction.affine (A := k) K ⟶ G) (z : K) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra k E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[k] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := k) E ⟶ G, ∃ w : E,
          AffineEtaleReduction.affineMap j ≫ q = p ∧ j w = z ∧
          ∀ r : NaiveOrthogonal.globalRing G,
            j (AffineEtaleReduction.coordinates _ (q ≫ (ComponentAffine.globalIso G).hom) r) =
              AffineEtaleReduction.coordinates _ (p ≫ (ComponentAffine.globalIso G).hom) r := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType G
  let f := AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom)
  obtain ⟨E,hE,hF,hA,hs⟩ := FiniteFieldPointSupport.finite_field_factor_with_element R f z
  letI := hE
  letI := hF
  letI := hA
  obtain ⟨j,hj,q,w,hq,hc,hw⟩ := hs
  let v := AffineEtaleReduction.affineMap q ≫ (ComponentAffine.globalIso G).inv
  refine ⟨E,hE,hF,hA,j,hj,v,w,?_,hw,?_⟩
  · dsimp only [v]
    rw [← Category.assoc,← AffineEtaleReduction.affineMap_comp,hq]
    dsimp only [f]
    rw [AffineEtaleReduction.affineMap_coordinates,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · intro r
    dsimp only [v]
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,
      AffineEtaleReduction.coordinates_affineMap] using hc r
end LocalDensityMass.AffineFiniteFieldPoints
