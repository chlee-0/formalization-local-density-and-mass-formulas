import LocalDensityMass.Foundations.OrthogonalGroups.PointIsometryBasic
import LocalDensityMass.Invariants.CanonicalSubmoduleBasisMatrixBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.IntegralPointDivisibility
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic
import LocalDensityMass.Lattice.UnramifiedLatticeBasic

/-! Integral norm-module actions transported through the unramified
norm equivalence, then detected on the same terminal source. No old canonical-action
producer or receiving preservation certificate is used. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O]
  [Algebra.Etale A O] [IsLocalRing O]

/-- The whole norm tensor action is the integral norm action
conjugated by the unramified norm equivalence. -/
def localEtaleNormPointAction (i : ℕ) (p : NaiveOrthogonal.Point L.gram O) :
    O ⊗[A] L.normLattice D.uniformizer i ≃ₗ[O]
      O ⊗[A] L.normLattice D.uniformizer i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  let c := L.localEtaleNormEquiv D (O := O) i
  let e := (L.localEtaleLattice (O := O)).originalPointIsometry
    (L.localEtalePointEquiv (O := O) p)
  exact c ≪≫ₗ e.normEquiv (algebraMap A O D.uniformizer) i ≪≫ₗ c.symm

/-- Every norm tensor retains the entire forward matrix value. -/
theorem localEtaleNormPointAction_coordinates (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    L.scalarSubmoduleMap _ (L.localEtaleNormPointAction D i p w) =
      p.matrix *ᵥ L.scalarSubmoduleMap _ w := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  let c := L.localEtaleNormEquiv D (O := O) i
  let native := L.localEtaleLattice (O := O)
  let q := L.localEtalePointEquiv (O := O) p
  let e := native.originalPointIsometry q
  change (c (c.symm (e.normEquiv (algebraMap A O D.uniformizer) i (c w)))).val = _
  rw [c.apply_symm_apply]
  change native.originalPointIsometry q (c w).val = _
  rw [native.originalPointIsometry_apply]
  exact congrArg (fun M => M *ᵥ L.scalarSubmoduleMap _ w)
    (L.localEtalePointEquiv_coordinates (O := O) p).1

/-- Every norm tensor retains the inverse matrix value. -/
theorem localEtaleNormPointAction_symm_coordinates (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    L.scalarSubmoduleMap _ ((L.localEtaleNormPointAction D i p).symm w) =
      p.inverse *ᵥ L.scalarSubmoduleMap _ w := by
  have h := L.localEtaleNormPointAction_coordinates D i p
    ((L.localEtaleNormPointAction D i p).symm w)
  rw [LinearEquiv.apply_symm_apply] at h
  calc
    L.scalarSubmoduleMap _ ((L.localEtaleNormPointAction D i p).symm w) =
        p.inverse *ᵥ (p.matrix *ᵥ L.scalarSubmoduleMap _
          ((L.localEtaleNormPointAction D i p).symm w)) := by
      rw [Matrix.mulVec_mulVec, p.inverse_mul, Matrix.one_mulVec]
    _ = p.inverse *ᵥ L.scalarSubmoduleMap _ w := congrArg (fun v => p.inverse *ᵥ v) h.symm

/-- The same whole normalized quadratic polynomial is preserved on all norm tensors. -/
theorem localEtaleNormPointAction_quadratic (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleNormPointAction D i p w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  let c := L.localEtaleNormEquiv D (O := O) i
  let native := L.localEtaleLattice (O := O)
  let e := native.originalPointIsometry (L.localEtalePointEquiv (O := O) p)
  have hp : algebraMap A O D.uniformizer ≠ 0 := fun h =>
    D.uniformizer_irreducible.ne_zero
      (LocalEtaleLattice.scalarInjective (A := A) (O := O) (h.trans (map_zero _).symm))
  calc
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.localEtaleNormPointAction D i p w) =
      native.integralQValue (algebraMap A O D.uniformizer) i
        (c (L.localEtaleNormPointAction D i p w)) :=
      (L.localEtaleNormEquiv_normalized D i (L.localEtaleNormPointAction D i p w)).symm
    _ = native.integralQValue (algebraMap A O D.uniformizer) i
        (e.normEquiv (algebraMap A O D.uniformizer) i (c w)) := by
      change native.integralQValue _ _ (c (c.symm _)) = _
      rw [c.apply_symm_apply]
      rfl
    _ = native.integralQValue (algebraMap A O D.uniformizer) i (c w) :=
      e.integralQValue (algebraMap A O D.uniformizer) hp i (c w)
    _ = L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w :=
      L.localEtaleNormEquiv_normalized D i w

variable [IsAdicComplete (maximalIdeal A) A]

/-- Terminal smoothness and the matrix detector turn the transported integral actions into preservation of the entire unsaturated norm image. -/
theorem terminalPoint_preserves_norm_image (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (v : Fin n → (L.geometricDilatationStage D m).carrier)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i))) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i)) := by
  let b := L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero
  let W := L.submoduleBasisMatrix (L.normLattice D.uniformizer i) b
  have hd : W.det ≠ 0 := L.submoduleBasisMatrix_det_ne_zero _ b
  have hvW : ∃ w, W.map (algebraMap A (L.geometricDilatationStage D m).carrier) *ᵥ w = v := by
    rw [← L.submoduleBasisMatrix_range _ b] at hv
    exact hv
  have ht := (L.geometricDilatationStage_matrix_range_iff_integralPoints D m hm W hd v).mp hvW
  rw [← L.submoduleBasisMatrix_range _ b]
  apply (L.geometricDilatationStage_matrix_range_iff_integralPoints D m hm W hd (p.matrix *ᵥ v)).mpr
  intro O _ _ _ _ _ g
  let q := NaiveOrthogonal.Point.map L.gram g p
  let vO : Fin n → O := fun k => g (v k)
  have hvO : vO ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)) := by
    rw [← L.submoduleBasisMatrix_range _ b]
    exact ht O g
  obtain ⟨w, hw⟩ := hvO
  have hq : q.matrix *ᵥ vO ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)) := by
    refine ⟨L.localEtaleNormPointAction D i q w, ?_⟩
    exact (L.localEtaleNormPointAction_coordinates D i q w).trans
      (congrArg (fun x => q.matrix *ᵥ x) hw)
  rw [← L.submoduleBasisMatrix_range _ b] at hq
  obtain ⟨x, hx⟩ := hq
  refine ⟨x, ?_⟩
  apply _root_.funext
  intro k
  exact (congrFun hx k).trans (g.toRingHom.map_mulVec p.matrix v k).symm

/-- Both universal matrices preserve the same complete norm tensor image. -/
theorem universalPoint_preserves_norm_image (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (v : Fin n → (L.geometricDilatationStage D m).carrier)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap
      (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i))) :
    (L.universalPoint D m).matrix *ᵥ v ∈ LinearMap.range
        (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i)) ∧
      (L.universalPoint D m).inverse *ᵥ v ∈ LinearMap.range
        (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i)) := by
  exact ⟨L.terminalPoint_preserves_norm_image D m hm i (L.universalPoint D m) v hv,
    L.terminalPoint_preserves_norm_image D m hm i (L.universalPoint D m)⁻¹ v hv⟩

end LocalDensityMass.BasedLattice
