import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineQuotient
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! Right coinvariants enter the whole scheme invariant algebra.
This retains the Γ-Spec coefficient map and the entire action equalizer. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.RightInvariantAffine
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {H : Over (NaiveOrthogonal.Base (A := k))} (j : H ⟶ affine (A := k) R)

/-- The full right coproduct equation implies the scheme-action
equalizer on the same global coefficient. No point detection or reducedness. -/
theorem coinvariant_mem (x : R)
    (hx : Algebra.TensorProduct.map (AlgHom.id k R)
      (NaiveOrthogonal.affineOverHomEquiv R H j) (comultiplication (A := k) R x) =
        x ⊗ₜ[k] (1 : NaiveOrthogonal.globalRing H)) :
    (NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) R) (𝟙 _)) x ∈ invariants j := by
  let G := affine (A := k) R
  let X := G ⊗ H
  let γ := NaiveOrthogonal.affineOverHomEquiv R G (𝟙 _)
  let θ := NaiveOrthogonal.affineOverHomEquiv R H j
  let p := NaiveOrthogonal.affineOverHomEquiv R X (fst G H)
  let q := NaiveOrthogonal.globalPullback (snd G H)
  have hc (v : X ⟶ G) : NaiveOrthogonal.globalPullback v (γ x) =
      NaiveOrthogonal.affineOverHomEquiv R X v x := by
    have h := AlgHom.congr_fun (NaiveOrthogonal.affineOverHomEquiv_comp R v (𝟙 G)) x
    simpa only [Category.comp_id,AlgHom.comp_apply] using h.symm
  have hq : NaiveOrthogonal.affineOverHomEquiv R X (snd G H ≫ j) = q.comp θ :=
    NaiveOrthogonal.affineOverHomEquiv_comp R (snd G H) j
  let t : R ⊗[k] NaiveOrthogonal.globalRing H →ₐ[k] NaiveOrthogonal.globalRing X :=
    Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
  have ht (z : R ⊗[k] R) :
      (Algebra.TensorProduct.lift p (q.comp θ) (fun _ _ => Commute.all _ _)) z =
        t (Algebra.TensorProduct.map (AlgHom.id k R) θ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp [t]
  change NaiveOrthogonal.globalPullback (action j) (γ x) =
    NaiveOrthogonal.globalPullback (fst G H) (γ x)
  rw [hc,hc]
  change NaiveOrthogonal.affineOverHomEquiv R X
    ((fst G H) * (snd G H ≫ j)) x = p x
  rw [AffinePrimitiveAdditiveMap.global_coordinates_mul,hq]
  change (Algebra.TensorProduct.lift p (q.comp θ) (fun _ _ => Commute.all _ _))
    (comultiplication (A := k) R x) = p x
  rw [ht,hx]
  simp [t]

/-- Scalar generation of the invariant algebra kills its
intersection with the whole restriction kernel. The residue functional is an
algebra map, so zero/nonreduced test algebras are never cancelled. -/
theorem coinvariant_kernel_zero
    (hscalar : Function.Surjective (algebraMap k (invariants j)))
    (ε : NaiveOrthogonal.globalRing H →ₐ[k] k) (x : R)
    (he : NaiveOrthogonal.affineOverHomEquiv R H j x = 0)
    (hx : Algebra.TensorProduct.map (AlgHom.id k R)
      (NaiveOrthogonal.affineOverHomEquiv R H j) (comultiplication (A := k) R x) =
        x ⊗ₜ[k] (1 : NaiveOrthogonal.globalRing H)) : x = 0 := by
  let γ := NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) R) (𝟙 _)
  let b : invariants j := ⟨γ x,coinvariant_mem R j x hx⟩
  obtain ⟨c,hc⟩ := hscalar b
  have hg : γ (algebraMap k R c) = γ x := by
    exact (γ.commutes c).trans (congrArg (fun z : invariants j => z.val) hc)
  have hcx : algebraMap k R c = x := AffinePrimitiveAdditiveMap.coeff_injective R hg
  have hz := congrArg ε he
  rw [← hcx,AlgHom.commutes,AlgHom.commutes,map_zero] at hz
  have hc0 : c = 0 := by simpa using hz
  rw [← hcx,hc0,map_zero]

end LocalDensityMass.RightInvariantAffine
