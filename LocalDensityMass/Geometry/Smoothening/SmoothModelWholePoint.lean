import LocalDensityMass.Geometry.Smoothening.SmoothModelStableTensor
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.WholeRhoFibre

/-! Formal units and whole fibre points on the same smooth source. -/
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
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The first-coordinate-one formal element uses the stable preimage. -/
def smoothSourceFormalMonoid (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.unitMonoid D (L.geometricDilatationStage D m).carrier :=
  L.unitMonoidPoint D (L.geometricDilatationStage D m).carrier (L.smoothSourceStableTensor D m hm p)

/-- The whole formal element has the same forward matrix. -/
theorem smoothSourceFormalMonoid_matrix (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier (L.smoothSourceFormalMonoid D m hm p)=p.matrix := by
  rw [L.unitMonoidMatrix_coordinates D (L.geometricDilatationStage D m).carrier]
  change 1+L.stableTensorMatrix D (L.geometricDilatationStage D m).carrier (L.smoothSourceStableTensor D m hm p)=p.matrix
  rw [L.smoothSourceStableTensor_matrix D m hm]
  abel

/-- Both stored inverse arrays give a two-sided formal unit. -/
def smoothSourceFormalUnit (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.unitMonoid D (L.geometricDilatationStage D m).carrier)ˣ where
  val := L.smoothSourceFormalMonoid D m hm p
  inv := L.smoothSourceFormalMonoid D m hm (NaiveOrthogonal.Point.inv L.gram p)
  val_inv := by
    letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
    apply L.unitMonoidMatrix_injective D (L.geometricDilatationStage D m).carrier
    calc
      _ = L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier (L.smoothSourceFormalMonoid D m hm p) *
          L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier
            (L.smoothSourceFormalMonoid D m hm (NaiveOrthogonal.Point.inv L.gram p)) :=
        (L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier).map_mul' _ _
      _ = 1 := by
        rw [L.smoothSourceFormalMonoid_matrix D m hm,
          L.smoothSourceFormalMonoid_matrix D m hm]
        exact p.mul_inverse
      _ = _ := (L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier).toOneHom.map_one'.symm
  inv_val := by
    letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
    apply L.unitMonoidMatrix_injective D (L.geometricDilatationStage D m).carrier
    calc
      _ = L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier
          (L.smoothSourceFormalMonoid D m hm (NaiveOrthogonal.Point.inv L.gram p)) *
          L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier (L.smoothSourceFormalMonoid D m hm p) :=
        (L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier).map_mul' _ _
      _ = 1 := by
        rw [L.smoothSourceFormalMonoid_matrix D m hm,
          L.smoothSourceFormalMonoid_matrix D m hm]
        exact p.inverse_mul
      _ = _ := (L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier).toOneHom.map_one'.symm

/-- No radical is taken: the entire Htilde-valued rho difference is zero. -/
theorem smoothSourceFormalUnit_rho_zero (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.stableTensorRhoDifference D (L.geometricDilatationStage D m).carrier (L.smoothSourceFormalUnit D m hm p).val.val.snd=0 := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
  change L.stableTensorRhoDifference D (L.geometricDilatationStage D m).carrier (L.smoothSourceStableTensor D m hm p)=0
  apply L.stableFormsTensorMatrix_injective D (L.geometricDilatationStage D m).carrier
  rw [map_zero,L.stableTensorRhoDifference_matrix D (L.geometricDilatationStage D m).carrier,
    L.smoothSourceStableTensor_matrix D m hm]
  rw [show (1:Matrix (Fin n) (Fin n) (L.geometricDilatationStage D m).carrier)+(p.matrix-1)=p.matrix from by abel,p.gram_eq,sub_self]

/-- The complete quotient dictionary constructs a whole fibre algebra point. -/
def smoothSourceWholeRhoPoint (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.wholeRhoFibreRing D →ₐ[A] (L.geometricDilatationStage D m).carrier :=
  (L.wholeRhoFibrePointEquiv D (L.geometricDilatationStage D m).carrier).symm
    ⟨L.smoothSourceFormalUnit D m hm p,L.smoothSourceFormalUnit_rho_zero D m hm p⟩

/-- Its entire formal unit is the two-sided unit, including its inverse. -/
theorem smoothSourceWholeRhoPoint_unit (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.wholeRhoFibrePointEquiv D (L.geometricDilatationStage D m).carrier (L.smoothSourceWholeRhoPoint D m hm p)).val=
      L.smoothSourceFormalUnit D m hm p :=
  congrArg Subtype.val ((L.wholeRhoFibrePointEquiv D (L.geometricDilatationStage D m).carrier).apply_symm_apply _)

/-- The forward matrix is recovered from the whole fibre point. -/
theorem smoothSourceWholeRhoPoint_matrix (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier
      (L.wholeRhoFibrePointEquiv D (L.geometricDilatationStage D m).carrier (L.smoothSourceWholeRhoPoint D m hm p)).val.val=
        p.matrix := by
  rw [L.smoothSourceWholeRhoPoint_unit D m hm]
  exact L.smoothSourceFormalMonoid_matrix D m hm p
/-- The same complete point also recovers the stored inverse matrix. -/
theorem smoothSourceWholeRhoPoint_inverse_matrix (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.unitMonoidMatrix D (L.geometricDilatationStage D m).carrier
      ((L.wholeRhoFibrePointEquiv D (L.geometricDilatationStage D m).carrier (L.smoothSourceWholeRhoPoint D m hm p)).val⁻¹).val=
        p.inverse := by
  rw [L.smoothSourceWholeRhoPoint_unit D m hm]
  exact L.smoothSourceFormalMonoid_matrix D m hm (NaiveOrthogonal.Point.inv L.gram p)
/-- The reverse coordinate arrow uses the universal isometry. -/
def smoothModelToWholeRhoCoordinateMap :
    L.wholeRhoFibreRing D →ₐ[A] (L.geometricDilatationStage D m).carrier :=
  L.smoothSourceWholeRhoPoint D m hm (L.smoothSourceIsometry D m hm)

end LocalDensityMass.BasedLattice
