import LocalDensityMass.Lattice.HyperbolicModelExtension
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawFamilyPullback
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTestsBasic

/-! The special-fibre map in Lemma `lem:beta-hyperbolic-extension` and the
stage coefficient comparison on every residue scheme test. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing MonoidalCategory
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

open AffineEtaleReduction

local notation "t" => (fun _ : Fin 1 => s)
local notation "M" => multiHyperbolicSum D L t
local notation "R_L" => GroupAlgebra.carrier (L.geometricDilatationStage D mL)
local notation "R_M" => GroupAlgebra.carrier (BasedLattice.geometricDilatationStage M D mM)
local notation "d" => Spec.map (CommRingCat.ofHom D.reduction)
local notation "e" => L.hyperbolicModelExtension D t mL mM hmL

/-- Base change of the one-plane extension, on the residue objects. -/
def hyperbolicResidueExtension :
    L.componentResidueObject D mL ⟶ (M).componentResidueObject D mM :=
  (L.componentResidueGroupIso D mL).inv ≫ (Over.pullback d).map e ≫
    ((M).componentResidueGroupIso D mM).hom

/-- The special-fibre extension preserves the group structures. -/
theorem hyperbolicResidueExtension_isMonHom :
    letI := L.componentResidueGroupObject D mL
    letI := (M).componentResidueGroupObject D mM
    IsMonHom (L.hyperbolicResidueExtension D s mL mM hmL) := by
  letI : GrpObj (affine (A := A) R_L) := (L.geometricDilatationStage D mL).group
  letI : GrpObj (affine (A := A) R_M) := ((M).geometricDilatationStage D mM).group
  letI : GrpObj (L.componentResiduePullback D mL) :=
    Functor.grpObjObj (F := Over.pullback d)
  letI : GrpObj ((M).componentResiduePullback D mM) :=
    Functor.grpObjObj (F := Over.pullback d)
  letI := L.componentResidueGroupObject D mL
  letI := (M).componentResidueGroupObject D mM
  letI := L.hyperbolicModelExtension_isMonHom D t mL mM hmL
  letI : IsMonHom ((Over.pullback d).map e) :=
    Functor.map.instIsMonHom (F := Over.pullback d) _ _ _
  letI : IsMonHom (L.componentResidueGroupIso D mL).hom :=
    CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (L.componentResidueGroupIso D mL).inv :=
    CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom ((M).componentResidueGroupIso D mM).hom :=
    CategoryTheory.isMonHom_ofIso _
  unfold hyperbolicResidueExtension
  infer_instance

/-- The special-fibre triangle over the stage coordinates. -/
theorem hyperbolicResidueExtension_stage :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.hyperbolicResidueExtension D s mL mM hmL).left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R_M →ₐ[A] κ ⊗[A] R_M).toRingHom) =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R_L →ₐ[A] κ ⊗[A] R_L).toRingHom) ≫ (e).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let isoL := (Over.forget (Spec (CommRingCat.of κ))).mapIso
    (L.componentResidueGroupIso D mL)
  let isoM := (Over.forget (Spec (CommRingCat.of κ))).mapIso
    ((M).componentResidueGroupIso D mM)
  change (isoL.inv ≫ ((Over.pullback d).map e).left ≫ isoM.hom) ≫ _ = _
  have hM : isoM.inv ≫ pullback.fst (affine (A := A) R_M).hom d = _ :=
    (M).componentResidueGroupIso_inv_stage D mM
  have hL : isoL.inv ≫ pullback.fst (affine (A := A) R_L).hom d = _ :=
    L.componentResidueGroupIso_inv_stage D mL
  have hfst : ((Over.pullback d).map e).left ≫ pullback.fst (affine (A := A) R_M).hom d =
      pullback.fst (affine (A := A) R_L).hom d ≫ (e).left := by
    exact pullback.lift_fst _ _ _
  simp only [← hM, ← hL, Category.assoc, Iso.hom_inv_id_assoc, hfst]
  exact (Category.assoc _ _ _).symm

/-- Every residue test evaluates the target stage by precomposing the source
evaluation with the coordinate hom of the integral extension. -/
theorem hyperbolicResidueExtension_evaluation
    (X : Over (Spec (CommRingCat.of κ))) (p : X ⟶ L.componentResidueObject D mL) :
    letI : Algebra A (NaiveOrthogonal.globalRing X) :=
      ((algebraMap κ (NaiveOrthogonal.globalRing X)).comp D.reduction).toAlgebra
    letI := L.componentResidueRingAlgebra D mL
    letI := (M).componentResidueRingAlgebra D mM
    let f_L := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
    let f_M := NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X
      (p ≫ L.hyperbolicResidueExtension D s mL mM hmL)
    (M).residueEvaluationCarrierHom D mM f_M =
      (L.residueEvaluationCarrierHom D mL f_L).comp (coordinates R_M e) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (NaiveOrthogonal.globalRing X) :=
    ((algebraMap κ (NaiveOrthogonal.globalRing X)).comp D.reduction).toAlgebra
  letI := L.componentResidueRingAlgebra D mL
  letI := (M).componentResidueRingAlgebra D mM
  let eκ := L.hyperbolicResidueExtension D s mL mM hmL
  let q := p ≫ eκ
  let f_L := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
  let f_M := NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X q
  let j_L : R_L →ₐ[A] κ ⊗[A] R_L := Algebra.TensorProduct.includeRight
  let j_M : R_M →ₐ[A] κ ⊗[A] R_M := Algebra.TensorProduct.includeRight
  let f := coordinates R_M e
  have h : q.left ≫ Spec.map (CommRingCat.ofHom j_M.toRingHom) =
      (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
    have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = (e).left :=
      congrArg (fun g => g.left) (affineMap_coordinates R_M e)
    calc
      _ = p.left ≫ (eκ.left ≫ Spec.map (CommRingCat.ofHom j_M.toRingHom)) :=
        Category.assoc _ _ _
      _ = p.left ≫ (Spec.map (CommRingCat.ofHom j_L.toRingHom) ≫ (e).left) :=
        congrArg (fun a => p.left ≫ a)
          (L.hyperbolicResidueExtension_stage D s mL mM hmL)
      _ = (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫ (e).left :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun a => (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫ a)
        hf.symm
  have h_M := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_M)
    (CommRingCat.of (κ ⊗[A] R_M)) q.left (CommRingCat.ofHom j_M.toRingHom)
  have h_L := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_L)
    (CommRingCat.of (κ ⊗[A] R_L)) p.left (CommRingCat.ofHom j_L.toRingHom)
  have h_f := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_M)
    (CommRingCat.of R_L) (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom))
    (CommRingCat.ofHom f.toRingHom)
  have h_eval := h_M.symm.trans
    ((congrArg (NaiveOrthogonal.globalHomEquiv X.left (CommRingCat.of R_M)) h).trans
      (h_f.trans (congrArg (fun a => CommRingCat.ofHom f.toRingHom ≫ a) h_L)))
  apply AlgHom.ext
  intro r
  calc
    (M).residueEvaluationCarrierHom D mM f_M r = f_M (j_M r) :=
      (M).residueEvaluationCarrierHom_apply D mM f_M r
    _ = f_L (j_L (f r)) :=
      congrArg (fun g : CommRingCat.of R_M ⟶ NaiveOrthogonal.globalRing X => g r) h_eval
    _ = L.residueEvaluationCarrierHom D mL f_L (f r) :=
      (L.residueEvaluationCarrierHom_apply D mL f_L (f r)).symm

end LocalDensityMass.BasedLattice
