import LocalDensityMass.Lattice.HyperbolicResidueIsometry
import LocalDensityMass.Lattice.HyperbolicResidueNaturality
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointNaturalityBasic
import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalSmooth
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! The represented extension of the old orthogonal action in Lemma H. -/

noncomputable section

open CategoryTheory Module
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ T U : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "bₗ" i:max => L.residualQuadraticBasis D i
local notation "bₘ" i:max => residualQuadraticBasis M D i
local notation "qₗ" i:max => L.residualQuadratic D i
local notation "qₘ" i:max => residualQuadratic D M i
local notation "Qₗ" i:max => ScalarExtension.quadratic (T := T) (qₗ i)
local notation "Qₘ" i:max => ScalarExtension.quadratic (T := T) (qₘ i)

private def oldPointIsometry (i : ℕ) (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) :
    (Qₗ i).IsometryEquiv (Qₗ i) :=
  ⟨(QuadraticOrthogonal.pointsOrthogonalEquiv (bₗ i) (qₗ i) T g).val, g.property⟩

private theorem oldPointIsometry_natural (i : ℕ) (φ : T →ₐ[κ] U)
    (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) (x : T ⊗[κ] L.Residual D i) :
    ScalarExtension.map φ (L.oldPointIsometry D i g x) =
      L.oldPointIsometry D i (QuadraticOrthogonal.pointMap (bₗ i) (qₗ i) φ g)
        (ScalarExtension.map φ x) :=
  QuadraticOrthogonal.action_natural (bₗ i) φ g.val.matrix x

/-- Extend the isometry by the identity on the added residual plane. -/
def hyperbolicResidualBlockIsometry (i : ℕ)
    (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) :
    (Qₘ i).IsometryEquiv (Qₘ i) := by
  by_cases hi : i = s
  · subst i
    let e := L.hyperbolicResidualIsometryAt D (T := T) s
    let a := (L.oldPointIsometry D s g).prod
      (QuadraticMap.IsometryEquiv.refl (hyperbolicReceivingPlaneQuadratic T))
    exact (e.trans a).trans e.symm
  · let e := L.hyperbolicResidualIsometryOff D (T := T) s i hi
    exact (e.trans (L.oldPointIsometry D i g)).trans e.symm

private theorem blockIsometry_off (i : ℕ) (hi : i ≠ s)
    (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) (z : T ⊗[κ] Residual D M i) :
    L.hyperbolicResidualTensorEquivOff D s i hi
      (L.hyperbolicResidualBlockIsometry D s i g z) =
    L.oldPointIsometry D i g (L.hyperbolicResidualTensorEquivOff D s i hi z) := by
  simp only [hyperbolicResidualBlockIsometry, dif_neg hi]
  exact (L.hyperbolicResidualTensorEquivOff D s i hi).apply_symm_apply _

private theorem blockIsometry_at
    (g : QuadraticOrthogonal.pointGroup (bₗ s) (qₗ s) T) (z : T ⊗[κ] Residual D M s) :
    L.hyperbolicResidualTensorEquivAt D s
      (L.hyperbolicResidualBlockIsometry D s s g z) =
    (L.oldPointIsometry D s g (L.hyperbolicResidualTensorEquivAt D s z).1,
      (L.hyperbolicResidualTensorEquivAt D s z).2) := by
  simp only [hyperbolicResidualBlockIsometry, dif_pos rfl]
  exact (L.hyperbolicResidualTensorEquivAt D s).apply_symm_apply _

/-- The two inverse matrix arrays of the extended isometry on a coefficient test. -/
def hyperbolicResidualBlockPoint (i : ℕ)
    (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) :
    QuadraticOrthogonal.pointGroup (bₘ i) (qₘ i) T :=
  QuadraticOrthogonal.isometryPoint (bₘ i) (qₘ i)
    (L.hyperbolicResidualBlockIsometry D s i g)

/-- The two splitting equations determine the whole block point, including its inverse. -/
theorem hyperbolicResidualBlockPoint_eq (i : ℕ)
    (old : (Qₗ i).IsometryEquiv (Qₗ i))
    (extended : (Qₘ i).IsometryEquiv (Qₘ i))
    (off : ∀ hi : i ≠ s,
      extended.toLinearEquiv ≪≫ₗ L.hyperbolicResidualTensorEquivOff D s i hi =
        L.hyperbolicResidualTensorEquivOff D s i hi ≪≫ₗ old.toLinearEquiv)
    (atScale : ∀ h : i = s, by
      subst i
      exact extended.toLinearEquiv ≪≫ₗ L.hyperbolicResidualTensorEquivAt D s =
        L.hyperbolicResidualTensorEquivAt D s ≪≫ₗ
          old.toLinearEquiv.prodCongr (LinearEquiv.refl T (Fin 2 → T))) :
    L.hyperbolicResidualBlockPoint D s i (QuadraticOrthogonal.isometryPoint (bₗ i) (qₗ i) old) =
      QuadraticOrthogonal.isometryPoint (bₘ i) (qₘ i) extended := by
  let p := QuadraticOrthogonal.isometryPoint (bₗ i) (qₗ i) old
  have hOld : (L.oldPointIsometry D i p).toLinearEquiv = old.toLinearEquiv :=
    congrArg Subtype.val (MulEquiv.apply_symm_apply
      (QuadraticOrthogonal.pointsOrthogonalEquiv (bₗ i) (qₗ i) T)
      ⟨old.toLinearEquiv, old.map_app'⟩)
  change QuadraticOrthogonal.isometryPoint (bₘ i) (qₘ i)
    (L.hyperbolicResidualBlockIsometry D s i p) = _
  apply congrArg (QuadraticOrthogonal.isometryPoint (bₘ i) (qₘ i))
  apply DFunLike.ext
  intro z
  by_cases hi : i = s
  · subst i
    apply (L.hyperbolicResidualTensorEquivAt D (T := T) s).injective
    rw [L.blockIsometry_at D s]
    exact ((LinearEquiv.congr_fun (atScale rfl) z).trans
      (congrArg (fun e => (e (L.hyperbolicResidualTensorEquivAt D s z).1,
        (L.hyperbolicResidualTensorEquivAt D s z).2)) hOld.symm)).symm
  · apply (L.hyperbolicResidualTensorEquivOff D (T := T) s i hi).injective
    rw [L.blockIsometry_off D s i hi]
    exact ((LinearEquiv.congr_fun (off hi) z).trans
      (LinearEquiv.congr_fun hOld.symm
        (L.hyperbolicResidualTensorEquivOff D s i hi z))).symm

/-- Coefficient change commutes with the block extension on full points. -/
theorem hyperbolicResidualBlockPoint_natural (i : ℕ) (φ : T →ₐ[κ] U)
    (g : QuadraticOrthogonal.pointGroup (bₗ i) (qₗ i) T) :
    QuadraticOrthogonal.pointMap (bₘ i) (qₘ i) φ (L.hyperbolicResidualBlockPoint D s i g) =
    L.hyperbolicResidualBlockPoint D s i (QuadraticOrthogonal.pointMap (bₗ i) (qₗ i) φ g) := by
  unfold hyperbolicResidualBlockPoint
  apply QuadraticOrthogonal.isometryPoint_natural
  intro z
  by_cases hi : i = s
  · subst i
    apply (L.hyperbolicResidualTensorEquivAt D (T := U) s).injective
    rw [← L.hyperbolicResidualTensorEquivAt_natural D s φ,
      L.blockIsometry_at D s, L.blockIsometry_at D s,
      ← L.hyperbolicResidualTensorEquivAt_natural D s φ z]
    exact congrArg (fun x => (x, fun j => φ ((L.hyperbolicResidualTensorEquivAt D s z).2 j)))
      (L.oldPointIsometry_natural D s φ g _)
  · apply (L.hyperbolicResidualTensorEquivOff D (T := U) s i hi).injective
    rw [← L.hyperbolicResidualTensorEquivOff_natural D s φ i hi,
      L.blockIsometry_off D s i hi, L.blockIsometry_off D s i hi,
      ← L.hyperbolicResidualTensorEquivOff_natural D s φ i hi z]
    exact L.oldPointIsometry_natural D i φ g _

/-- The coordinate pullback is obtained from the universal full point. -/
def hyperbolicResidualBlockCoordinates (i : ℕ) :
    residualQuadraticRing M D i →ₐ[κ] L.residualQuadraticRing D i :=
  (QuadraticOrthogonal.represented (bₘ i) (qₘ i)).symm
    (L.hyperbolicResidualBlockPoint D s i
      (QuadraticOrthogonal.represented (bₗ i) (qₗ i) (AlgHom.id κ (L.residualQuadraticRing D i))))

/-- The coordinate pullback recovers the block extension on every coefficient test. -/
theorem hyperbolicResidualBlockCoordinates_represented (i : ℕ)
    (f : L.residualQuadraticRing D i →ₐ[κ] T) :
    QuadraticOrthogonal.represented (bₘ i) (qₘ i)
      (f.comp (L.hyperbolicResidualBlockCoordinates D s i)) =
    L.hyperbolicResidualBlockPoint D s i (QuadraticOrthogonal.represented (bₗ i) (qₗ i) f) := by
  let idₗ := AlgHom.id κ (L.residualQuadraticRing D i)
  let p := QuadraticOrthogonal.represented (bₗ i) (qₗ i) idₗ
  have huniv : QuadraticOrthogonal.represented (bₘ i) (qₘ i)
      (L.hyperbolicResidualBlockCoordinates D s i) =
      L.hyperbolicResidualBlockPoint D s i p :=
    Equiv.apply_symm_apply (QuadraticOrthogonal.represented (bₘ i) (qₘ i)) _
  have htest : QuadraticOrthogonal.pointMap (bₗ i) (qₗ i) f p =
      QuadraticOrthogonal.represented (bₗ i) (qₗ i) f :=
    (QuadraticOrthogonal.represented_natural (bₗ i) (qₗ i) f idₗ).symm.trans
      (congrArg (QuadraticOrthogonal.represented (bₗ i) (qₗ i)) (AlgHom.comp_id f))
  calc
    _ = QuadraticOrthogonal.pointMap (bₘ i) (qₘ i) f
        (QuadraticOrthogonal.represented (bₘ i) (qₘ i)
          (L.hyperbolicResidualBlockCoordinates D s i)) :=
      QuadraticOrthogonal.represented_natural (bₘ i) (qₘ i) f _
    _ = QuadraticOrthogonal.pointMap (bₘ i) (qₘ i) f
        (L.hyperbolicResidualBlockPoint D s i p) := congrArg _ huniv
    _ = L.hyperbolicResidualBlockPoint D s i
        (QuadraticOrthogonal.pointMap (bₗ i) (qₗ i) f p) :=
      L.hyperbolicResidualBlockPoint_natural D s i f p
    _ = _ := congrArg _ htest

/-- The map of the full residual orthogonal schemes over the residue field. -/
def hyperbolicResidualBlockMap (i : ℕ) :
    Over.mk (L.residualQuadraticProjection D i) ⟶ Over.mk (residualQuadraticProjection M D i) :=
  AffineEtaleReduction.affineMap (L.hyperbolicResidualBlockCoordinates D s i)

end LocalDensityMass.BasedLattice
