import LocalDensityMass.Foundations.FlatDescent.StableTensorLower
import LocalDensityMass.Foundations.Smoothness.EtaleStagePoints
import LocalDensityMass.Geometry.Smoothening.SmootheningGroup
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointDivisibility

/-! Unsaturated stable tensors on the same smooth universal source. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem choSmoothMatrix_range (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.Smooth A S] (M : Matrix (Fin n) (Fin n) S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
        ∃ Y : O ⊗[A] L.stableEnd D,
          L.stableTensorMatrix D O Y=M.map g) :
    ∃ Y : S ⊗[A] L.stableEnd D,
      L.stableTensorMatrix D S Y=M := by
  classical
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  let d : A := (2:A)*L.gram.det
  have hd : d≠0 := mul_ne_zero two_ne_zero L.initialEnd_gramBound.1
  let Z := L.stableTensorMatrixLower D S M
  let b := L.stableTensorBasis D S
  have hc : ∀ j,algebraMap A S d ∣ b.repr Z j := by
    intro j
    apply SmoothIntegralPointDivisibility.scalar_dvd_of_points d hd
    intro O _ _ _ _ _ g
    obtain ⟨Y,hY⟩ := h O g
    have ht : TensorProduct.map g.toLinearMap LinearMap.id Z=algebraMap A O d • Y := by
      apply L.stableTensorMatrix_injective D O
      calc
        _ = (L.stableTensorMatrix D S Z).map g :=
          L.stableTensorMatrix_natural D S g Z
        _ = (algebraMap A S d • M).map g :=
          congrArg (fun X : Matrix (Fin n) (Fin n) S => X.map g)
            (L.stableTensorMatrixLower_matrix D S M)
        _ = algebraMap A O d • M.map g := by
          ext i j
          change g (algebraMap A S d*M i j)=algebraMap A O d*g (M i j)
          rw [map_mul,AlgHom.commutes]
        _ = _ := by rw [map_smul,hY]
    refine ⟨(L.stableTensorBasis D O).repr Y j,?_⟩
    rw [L.stableTensorBasis_natural D S g,ht,map_smul]
    rfl
  choose v hv using hc
  let Y := b.equivFun.symm v
  have hz : Z=algebraMap A S d • Y := by
    apply b.repr.injective
    ext j
    rw [map_smul]
    change b.repr Z j=algebraMap A S d*b.repr Y j
    have hy : b.repr Y j=v j := congrFun (b.equivFun.apply_symm_apply v) j
    rw [hy]
    exact hv j
  refine ⟨Y,?_⟩
  have he : algebraMap A S d • L.stableTensorMatrix D S Y=
      algebraMap A S d • M := by
    rw [←map_smul,←hz]
    exact L.stableTensorMatrixLower_matrix D S M
  ext i j
  have hr : IsSMulRegular S d :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hd)
  apply hr
  simp only [Algebra.smul_def]
  have hek := congrFun (congrFun he i) j
  simpa only [Matrix.smul_apply,smul_eq_mul] using hek

/-- The universal isometry on the numerically terminal source. -/
def smoothSourceIsometry (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
  exact L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m _ (AlgHom.id A _)

private theorem choSmoothSource_preimage (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    ∃ Y : (L.geometricDilatationStage D m).carrier ⊗[A] L.stableEnd D,
      L.stableTensorMatrix D (L.geometricDilatationStage D m).carrier Y=p.matrix-1 := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
  apply choSmoothMatrix_range L D _ (p.matrix-1)
  intro O _ _ _ _ _ g
  refine ⟨L.etaleStableTensor D O (NaiveOrthogonal.Point.mapHom L.gram g p),?_⟩
  rw [L.etaleStableTensor_matrix D O]
  change p.matrix.map g-1=(p.matrix-1).map g
  rw [Matrix.map_sub g g.map_sub,Matrix.map_one g g.map_zero g.map_one]


/-- Stable tensor preimage. All integral-point divisibility is proved internally. -/
def smoothSourceStableTensor (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.stableEnd D :=
  (choSmoothSource_preimage L D m hm p).choose

/-- Matrix equation in the unsaturated lattice. -/
theorem smoothSourceStableTensor_matrix (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.stableTensorMatrix D (L.geometricDilatationStage D m).carrier
      (L.smoothSourceStableTensor D m hm p)=p.matrix-1 :=
  (choSmoothSource_preimage L D m hm p).choose_spec

/-- Both stored matrix arrays retain the source and stage index. -/
theorem smoothSourceStableTensor_inverse_matrix (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.stableTensorMatrix D (L.geometricDilatationStage D m).carrier
      (L.smoothSourceStableTensor D m hm (NaiveOrthogonal.Point.inv L.gram p))=
        p.inverse-1 :=
  L.smoothSourceStableTensor_matrix D m hm (NaiveOrthogonal.Point.inv L.gram p)
end LocalDensityMass.BasedLattice
