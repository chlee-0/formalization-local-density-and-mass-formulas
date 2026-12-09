import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlock
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic

/-! Source lem3b integral E/Z/Y extraction through the same naive and smoothening models. Every inverse/scalar/whole coordinate retained.
Block choice and rank decrease are separate obligations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {n j : ℕ}
variable (L : BasedLattice A F n) (π : A) (s : ℕ) (hπ : π ≠ 0)
variable (g : NaiveOrthogonal.Point L.gram A) (W : Matrix (Fin n) (Fin j) A)
  (E : Matrix (Fin j) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
variable (hE : IsUnit E.det)
  (hC : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=π^s • E)
  (hZY : ((1-g.matrix)*W).transpose*L.gram=π^s • Y)

/-- Source block image matrix Z, retaining its integral lifts W. -/
def integralWallBlockZ : Matrix (Fin n) (Fin j) A := (1-g.matrix)*W

/-- Source C from eq3a applied to the image-lattice lifts. -/
def integralWallBlockC : Matrix (Fin j) (Fin j) A := WallBlock.coefficients L.gram (L.integralWallBlockZ g W) W

include hπ hC hZY in
/-- Normalized YZ is derived from g/Gram/W/C, without an extra premise. -/
theorem integralWallBlock_YZ : Y*(L.integralWallBlockZ g W)=E+E.transpose :=
  WallBlock.normalized_equation L.gram g.matrix (π^s) (pow_ne_zero s hπ) W E Y
    L.gram_symmetric (by simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using g.gram_eq) hC hZY

/-- Source lem3b, integral h group point; both inverse laws
and entire Gram equation are proved, not supplied as certificates. -/
def integralWallBlockPoint : NaiveOrthogonal.Point L.gram A :=
  WallBlock.imagePoint L.gram (π^s) (pow_ne_zero s hπ) g W E Y L.gram_symmetric hE hC hZY

/-- Same forward integral matrix from source eq3f. -/
theorem integralWallBlockPoint_matrix :
    (L.integralWallBlockPoint π s hπ g W E Y hE hC hZY).matrix =
      1-(L.integralWallBlockZ g W)*E⁻¹*Y := rfl

/-- Same inverse integral matrix from source eq3f. -/
theorem integralWallBlockPoint_inverse :
    (L.integralWallBlockPoint π s hπ g W E Y hE hC hZY).inverse =
      1-(L.integralWallBlockZ g W)*(E⁻¹).transpose*Y := rfl

variable (T : Type u) [CommRing T] [Algebra A T]

/-- All-algebra scalar point keeps both matrices, including
zero and nonflat receiving algebras. -/
def integralWallBlockScalarPoint : NaiveOrthogonal.Point L.gram T :=
  NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T)
    (L.integralWallBlockPoint π s hπ g W E Y hE hC hZY)

/-- Every scalar forward coefficient has the same normalized block formula. -/
theorem integralWallBlockScalarPoint_matrix :
    (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY T).matrix =
      WallBlock.factor ((L.integralWallBlockZ g W).map (algebraMap A T))
        (E.map (algebraMap A T)) (Y.map (algebraMap A T)) :=
  WallBlock.factor_map (algebraMap A T) (L.integralWallBlockZ g W) E Y hE

/-- Every scalar inverse coefficient has the same transpose-inverse formula. -/
theorem integralWallBlockScalarPoint_inverse :
    (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY T).inverse =
      WallBlock.inverse ((L.integralWallBlockZ g W).map (algebraMap A T))
        (E.map (algebraMap A T)) (Y.map (algebraMap A T)) :=
  WallBlock.inverse_factor_map (algebraMap A T) (L.integralWallBlockZ g W) E Y hE

/-- Point naturality preserves all coordinates. No smoothness,
flatness, field or injectivity restriction on the scalar map. -/
theorem integralWallBlockScalarPoint_natural {S U : Type u} [CommRing S] [Algebra A S]
    [CommRing U] [Algebra A U] (φ : S →ₐ[A] U) :
    NaiveOrthogonal.Point.mapHom L.gram φ
      (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY S) =
        L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY U := by
  apply NaiveOrthogonal.Point.ext
  · ext r c
    exact φ.commutes _
  · ext r c
    exact φ.commutes _

/-- Over the same fraction field, the full C-inverse formula of eq3f
agrees with the constructed integral factor, retaining all matrices. -/
theorem integralWallBlockPoint_fraction :
    (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix =
      1-(L.integralWallBlockZ g W).map (algebraMap A F) *
        ((L.integralWallBlockC g W).map (algebraMap A F))⁻¹ *
        ((L.integralWallBlockZ g W).map (algebraMap A F)).transpose *
        L.gram.map (algebraMap A F) := by
  let φ := algebraMap A F
  have ha : φ (π^s) ≠ 0 := by
    intro hh
    apply pow_ne_zero s hπ
    apply IsFractionRing.injective A F
    simpa only [map_zero] using hh
  have he : IsUnit (E.map φ).det := by
    have hd : φ E.det=(E.map φ).det := φ.map_det E
    rw [← hd]
    exact hE.map φ
  have hc : (L.integralWallBlockC g W).map φ=φ (π^s) • E.map φ := by
    have hm := congrArg (fun B => B.map φ) hC
    simpa only [integralWallBlockC, integralWallBlockZ, Matrix.map_smul' φ (π^s) E (map_mul φ)] using hm
  have hz : ((L.integralWallBlockZ g W).map φ).transpose*L.gram.map φ=φ (π^s) • Y.map φ := by
    have hm := congrArg (fun B => B.map φ) hZY
    simpa only [integralWallBlockZ, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_smulₛₗ φ φ (π^s) (fun x => map_mul φ _ x)] using hm
  rw [integralWallBlockScalarPoint_matrix, hc]
  exact WallBlock.factor_full_coefficients (L.gram.map φ) (φ (π^s)) ha
    ((L.integralWallBlockZ g W).map φ) (E.map φ) (Y.map φ) he hz

section Source
variable {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable (D : DyadicBase A κ) (m : ℕ)

/-- Source smoothening point obtained from the constructed block
isometry, on every smooth test algebra at every retained stage. -/
def wallBlockAlgebraMap [Algebra.Smooth A T] :
    (L.geometricDilatationStage D m).carrier →ₐ[A] T :=
  L.isometryAlgebraMap D m T (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY T)

/-- Entire naive coordinate algebra comparison retains both matrices. -/
theorem wallBlockAlgebraMap_comparison [Algebra.Smooth A T] :
    (L.wallBlockAlgebraMap π s hπ g W E Y hE hC hZY T D m).comp
        (L.geometricDilatationSourceCoordinateMap D m) =
      NaiveOrthogonal.lift L.gram (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY T) :=
  L.isometryAlgebraMap_comparison D m T _

/-- All test coefficients commute with each smooth-test scalar map. -/
theorem wallBlockAlgebraMap_natural {S U : Type u} [CommRing S] [Algebra A S]
    [Algebra.Smooth A S] [CommRing U] [Algebra A U] [Algebra.Smooth A U] (φ : S →ₐ[A] U) :
    φ.comp (L.wallBlockAlgebraMap π s hπ g W E Y hE hC hZY S D m) =
      L.wallBlockAlgebraMap π s hπ g W E Y hE hC hZY U D m := by
  rw [wallBlockAlgebraMap, L.isometryAlgebraMap_natural]
  rw [L.integralWallBlockScalarPoint_natural]
  rfl
/-- Forward coordinates in the entire naive-comparison. -/
theorem wallBlockAlgebraMap_forward [Algebra.Smooth A T] (r c : Fin n) :
    L.wallBlockAlgebraMap π s hπ g W E Y hE hC hZY T D m
      ((L.geometricDilatationSourceCoordinateMap D m)
        (Ideal.Quotient.mk _ (MvPolynomial.X (false,r,c)))) =
      WallBlock.factor ((L.integralWallBlockZ g W).map (algebraMap A T))
        (E.map (algebraMap A T)) (Y.map (algebraMap A T)) r c := by
  have hc := congrArg (fun f => f (Ideal.Quotient.mk _ (MvPolynomial.X (false,r,c))))
    (L.wallBlockAlgebraMap_comparison π s hπ g W E Y hE hC hZY T D m)
  simpa only [AlgHom.comp_apply, NaiveOrthogonal.lift_forward, integralWallBlockScalarPoint_matrix] using hc

/-- Inverse coordinates retain the transpose-inverse block, not just Q. -/
theorem wallBlockAlgebraMap_inverse [Algebra.Smooth A T] (r c : Fin n) :
    L.wallBlockAlgebraMap π s hπ g W E Y hE hC hZY T D m
      ((L.geometricDilatationSourceCoordinateMap D m)
        (Ideal.Quotient.mk _ (MvPolynomial.X (true,r,c)))) =
      WallBlock.inverse ((L.integralWallBlockZ g W).map (algebraMap A T))
        (E.map (algebraMap A T)) (Y.map (algebraMap A T)) r c := by
  have hc := congrArg (fun f => f (Ideal.Quotient.mk _ (MvPolynomial.X (true,r,c))))
    (L.wallBlockAlgebraMap_comparison π s hπ g W E Y hE hC hZY T D m)
  simpa only [AlgHom.comp_apply, NaiveOrthogonal.lift_inverse, integralWallBlockScalarPoint_inverse] using hc

/-- Same manuscript uniformizer/scale source entrypoint: hπ is supplied by the
DyadicBase, and YZ/inverse/isometry proofs are constructed internally. -/
def uniformizerWallBlockAlgebraMap [Algebra.Smooth A T]
    (hCD : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=D.uniformizer^s • E)
    (hZD : ((1-g.matrix)*W).transpose*L.gram=D.uniformizer^s • Y) :
    (L.geometricDilatationStage D m).carrier →ₐ[A] T :=
  L.wallBlockAlgebraMap D.uniformizer s D.uniformizer_irreducible.ne_zero g W E Y hE hCD hZD T D m

/-- Full naive algebra values of the same uniformizer entrypoint. -/
theorem uniformizerWallBlockAlgebraMap_comparison [Algebra.Smooth A T]
    (hCD : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=D.uniformizer^s • E)
    (hZD : ((1-g.matrix)*W).transpose*L.gram=D.uniformizer^s • Y) :
    (L.uniformizerWallBlockAlgebraMap s g W E Y hE T D m hCD hZD).comp
      (L.geometricDilatationSourceCoordinateMap D m) =
      NaiveOrthogonal.lift L.gram
        (L.integralWallBlockScalarPoint D.uniformizer s D.uniformizer_irreducible.ne_zero
          g W E Y hE hCD hZD T) :=
  L.wallBlockAlgebraMap_comparison D.uniformizer s D.uniformizer_irreducible.ne_zero g W E Y hE hCD hZD T D m

end Source
end LocalDensityMass.BasedLattice
