import LocalDensityMass.Geometry.Kernel.SchemeKernel.ClosedGaKernel
import LocalDensityMass.Foundations.Unipotence.GaExtensionDifference

/-! The given closed normal Ga is the unit pullback of its invariant projection. The canonical right-action kernel-pair comparison
and unique all-test differences are constructed; fppf covers are separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ClosedGa
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericTorsorGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)), (GroupSchemeKernel.pointHom jGa X).range.Normal)

local instance ownG : GrpObj (G) := (inferInstance : GrpObj G)
local instance ownN : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance ownQ : GrpObj ((quotientObject jGa hN)) := (quotientGroup jGa hN)
local instance ownQMap : IsMonHom ((projection jGa hN)) := (projection_isMonHom jGa hN)
local instance ownGaMap : IsMonHom (jGa) := (inferInstance : IsMonHom jGa)

/-- Same chosen Ga is the entire unit pullback of the constructed q. -/
theorem cokernel_isPullback : IsPullback
    (jGa) (toUnit _)
    ((projection jGa hN)) η[(quotientObject jGa hN)] := by
  exact (IsPullback.of_hasPullback ((projection jGa hN))
    η[(quotientObject jGa hN)]).of_iso
    (cokernelKernelIso (jGa := jGa) (hN := hN)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change GroupSchemeKernel.inclusion ((projection jGa hN)) =
        cokernelKernelToGa (jGa := jGa) (hN := hN) ≫ jGa
      exact (cokernelKernelToGa_triangle (jGa := jGa) (hN := hN)).symm)
    (by exact Subsingleton.elim _ _) (by simp) (by simp)

/-- The canonical Ga right-action map is an isomorphism onto the
whole q-kernel pair. No action-isomorphism certificate is supplied. -/
def cokernelTorsorIso :
    G ⊗ AdditiveGroupScheme.object κ ≅
      pullback ((projection jGa hN)) ((projection jGa hN)) :=
  GaExtensionDifference.canonicalIso _ _ (cokernel_isPullback (jGa := jGa) (hN := hN))

theorem cokernelTorsorIso_projections :
    (cokernelTorsorIso (jGa := jGa) (hN := hN)).hom ≫ pullback.fst
      ((projection jGa hN)) ((projection jGa hN)) = fst _ _ ∧
    (cokernelTorsorIso (jGa := jGa) (hN := hN)).hom ≫ pullback.snd
      ((projection jGa hN)) ((projection jGa hN)) =
      fst _ _ * (snd _ _ ≫ jGa) :=
  ⟨GaExtensionDifference.toPair_fst _ _ (cokernel_isPullback (jGa := jGa) (hN := hN)),
    GaExtensionDifference.toPair_snd _ _ (cokernel_isPullback (jGa := jGa) (hN := hN))⟩

/-- Every same-q pair has a unique chosen-Ga right difference,
including arbitrary nonreduced test schemes. -/
theorem cokernel_unique_difference (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ G)
    (h : p ≫ (projection jGa hN) =
      q ≫ (projection jGa hN)) :
    ∃! a : X ⟶ AdditiveGroupScheme.object κ,
      p * (a ≫ jGa) = q := by
  let hk := cokernel_isPullback (jGa := jGa) (hN := hN)
  refine ⟨GaExtensionDifference.difference _ _ hk p q h,?_,?_⟩
  · change p * (GaExtensionDifference.difference _ _ hk p q h ≫
      jGa) = q
    rw [GaExtensionDifference.difference_inclusion]
    exact mul_inv_cancel_left p q
  · intro a ha
    apply GaExtensionDifference.difference_unique _ _ hk p q h a
    have hh := congrArg (fun z => p⁻¹ * z) ha
    simpa only [← mul_assoc,inv_mul_cancel,one_mul] using hh
end LocalDensityMass.ClosedGa
