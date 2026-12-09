import LocalDensityMass.Foundations.OrthogonalGroups.SymmetryScalarNaturality
import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryBasic

/-! An affine nonsingular-vector open over a receiving field, with
whole symmetry coordinates and every prescribed field evaluation.
Connectedness follows from the domain localization. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticSymmetryFamily
variable {k K M : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup M] [Module k M] [Module.Free k M] {r : ℕ}
  (b : Basis (Fin r) k M) (Q : QuadraticForm k M)

/-- Literal quadratic value of the universal receiving vector. -/
def polynomial : MvPolynomial (Fin r) K :=
  ScalarExtension.quadratic (T := MvPolynomial (Fin r) K) Q
    (ScalarExtension.coordinateVector b MvPolynomial.X)

/-- The polynomial evaluation is a k-algebra map, preserving K scalars. -/
def evaluation (v : K ⊗[k] M) : MvPolynomial (Fin r) K →ₐ[k] K :=
  (MvPolynomial.aeval ((b.baseChange K).equivFun v)).restrictScalars k

/-- The universal quadratic polynomial evaluates to the entire receiving Q. -/
theorem polynomial_evaluation (v : K ⊗[k] M) :
    evaluation b v (polynomial b Q (K := K)) = ScalarExtension.quadratic (T := K) Q v := by
  rw [polynomial,← ScalarExtension.quadratic_natural,ScalarExtension.coordinateVector_natural]
  have he : (fun j => evaluation b v (MvPolynomial.X j)) = (b.baseChange K).equivFun v := by
    funext j
    simp [evaluation]
  rw [he,ScalarExtension.coordinateVector_coordinates]

/-- A nonsingular vector proves the whole parameter polynomial nonzero. -/
theorem polynomial_ne_zero (v : K ⊗[k] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) : polynomial b Q (K := K) ≠ 0 := by
  intro hz
  have h := polynomial_evaluation b Q v
  rw [hz,map_zero] at h
  exact hv h.symm

/-- The nonsingular-vector principal open, before choosing endpoints. -/
def Ring := Localization.Away (polynomial b Q (K := K))

instance ringCommRing : CommRing (Ring b Q (K := K)) :=
  inferInstanceAs (CommRing (Localization.Away (polynomial b Q (K := K))))

instance ringPolynomialAlgebra : Algebra (MvPolynomial (Fin r) K) (Ring b Q (K := K)) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin r) K) (Localization.Away (polynomial b Q (K := K))))

instance ringLocalization : IsLocalization.Away (polynomial b Q (K := K)) (Ring b Q (K := K)) :=
  inferInstanceAs (IsLocalization.Away (polynomial b Q (K := K))
    (Localization.Away (polynomial b Q (K := K))))

instance ringAlgebra : Algebra k (Ring b Q (K := K)) :=
  ((algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K))).comp
    (algebraMap k (MvPolynomial (Fin r) K))).toAlgebra

instance ringTower : IsScalarTower k (MvPolynomial (Fin r) K) (Ring b Q (K := K)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance ringKAlgebra : Algebra K (Ring b Q (K := K)) :=
  ((algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K))).comp
    (algebraMap K (MvPolynomial (Fin r) K))).toAlgebra

instance ringKTower : IsScalarTower K (MvPolynomial (Fin r) K) (Ring b Q (K := K)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance ringScalarTower : IsScalarTower k K (Ring b Q (K := K)) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K)) (algebraMap k (MvPolynomial (Fin r) K) a) =
      algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K)) (algebraMap K (MvPolynomial (Fin r) K) (algebraMap k K a))
    rw [IsScalarTower.algebraMap_apply k K (MvPolynomial (Fin r) K)])

/-- A nonzero norm gives a domain, hence no geometric reducedness
or connectedness certificate is received. -/
theorem ring_domain (v : K ⊗[k] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) : IsDomain (Ring b Q (K := K)) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (polynomial_ne_zero b Q v hv))

/-- The universal vector over the localized coordinate ring. -/
def vector : Ring b Q (K := K) ⊗[k] M :=
  ScalarExtension.map (Algebra.algHom k (MvPolynomial (Fin r) K) (Ring b Q (K := K)))
    (ScalarExtension.coordinateVector b MvPolynomial.X)

/-- Its norm is the same polynomial, under the true localization map. -/
theorem vector_norm : ScalarExtension.quadratic Q (vector b Q (K := K)) =
    algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K)) (polynomial b Q (K := K)) :=
  ScalarExtension.quadratic_natural _ _ _

/-- The inverse norm is a localized scalar with its whole equation. -/
theorem inverse_norm : IsLocalization.Away.invSelf (S := Ring b Q (K := K)) (polynomial b Q (K := K)) *
    ScalarExtension.quadratic Q (vector b Q (K := K)) = 1 := by
  rw [vector_norm,mul_comm]
  exact IsLocalization.Away.mul_invSelf _

/-- Both universal matrix arrays and the entire Q are represented. -/
def point [CharP k 2] : QuadraticOrthogonal.pointGroup b Q (Ring b Q (K := K)) :=
  QuadraticOrthogonal.unitSymmetryPoint b Q (vector b Q (K := K))
    (IsLocalization.Away.invSelf (polynomial b Q (K := K))) (inverse_norm b Q (K := K))

/-- A field vector with nonzero norm gives an evaluation of the whole
localized ring. It is not a map defined only on selected coordinates. -/
def lift (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    Ring b Q (K := K) →ₐ[k] K where
  __ := IsLocalization.Away.lift (polynomial b Q (K := K))
    (show IsUnit (evaluation b v (polynomial b Q (K := K))) from
      (polynomial_evaluation b Q v).symm ▸ hv.isUnit)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) K) (Ring b Q (K := K))]
    exact (IsLocalization.Away.lift_eq (polynomial b Q (K := K))
      ((polynomial_evaluation b Q v).symm ▸ hv.isUnit) _).trans ((evaluation b v).commutes a)

/-- Every polynomial coefficient retains its literal receiving evaluation. -/
theorem lift_algebraMap (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0)
    (p : MvPolynomial (Fin r) K) :
    lift b Q v hv (algebraMap _ (Ring b Q (K := K)) p) = evaluation b v p :=
  IsLocalization.Away.lift_eq (polynomial b Q (K := K))
    ((polynomial_evaluation b Q v).symm ▸ hv.isUnit) p

/-- The localized evaluation retains every K scalar, not just k scalars. -/
theorem lift_scalars (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    (lift b Q v hv).comp (Algebra.algHom k K (Ring b Q (K := K))) = AlgHom.id k K := by
  apply AlgHom.ext
  intro a
  change lift b Q v hv (algebraMap K (Ring b Q (K := K)) a) = a
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin r) K) (Ring b Q (K := K)),lift_algebraMap]
  simp [evaluation]

/-- The entire universal vector specializes to the chosen base-field vector. -/
theorem vector_lift (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    ScalarExtension.map (lift b Q v hv) (vector b Q (K := K)) = v := by
  rw [vector,ScalarExtension.coordinateVector_natural,ScalarExtension.coordinateVector_natural]
  have he : (fun j : Fin r => lift b Q v hv
      (algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K)) (MvPolynomial.X j))) =
      (b.baseChange K).equivFun v := by
    funext j
    rw [lift_algebraMap]
    simp [evaluation]
  change ScalarExtension.coordinateVector b
    (fun j => lift b Q v hv (algebraMap (MvPolynomial (Fin r) K) (Ring b Q (K := K)) (MvPolynomial.X j))) = v
  rw [he,ScalarExtension.coordinateVector_coordinates]

/-- Every chosen field direction recovers the same symmetry point,
not only its point class or forward matrix. -/
theorem point_lift [CharP k 2] [CharP K 2] (v : K ⊗[k] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    QuadraticOrthogonal.pointMap (T := Ring b Q (K := K)) (U := K) b Q (lift b Q v hv) (point b Q (K := K)) =
      QuadraticOrthogonal.symmetryPoint b Q v hv := by
  have h := QuadraticOrthogonal.unitSymmetryPoint_field (T := Ring b Q (K := K)) b Q K (lift b Q v hv)
    (vector b Q (K := K)) (IsLocalization.Away.invSelf (polynomial b Q (K := K))) (inverse_norm b Q (K := K))
    (show ScalarExtension.quadratic Q (ScalarExtension.map (lift b Q v hv) (vector b Q (K := K))) ≠ 0 by
      rw [vector_lift]; exact hv)
  simpa only [point,vector_lift] using h

/-- The Spec family is connected once an endpoint exists. -/
theorem connected (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    ConnectedSpace (AffineEtaleReduction.affine (A := k) (Ring b Q (K := K))).left := by
  letI := ring_domain b Q v hv
  exact inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of (Ring b Q (K := K)))))

/-- Whole residue field reduced-target coordinates, derived from reducedness of this parameter ring rather than postulated. -/
def coordinates [CharP k 2] (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    (QuadraticOrthogonal.Ring b Q ⧸ nilradical (QuadraticOrthogonal.Ring b Q)) →ₐ[k] Ring b Q (K := K) := by
  letI := ring_domain b Q v hv
  exact ReducedCoordinates.factor ((QuadraticOrthogonal.represented b Q).symm (point b Q (K := K)))

/-- Every endpoint of the reduced scheme family has its whole symmetry coordinates. No scalar point density is invoked. -/
theorem coordinates_lift [CharP k 2] [CharP K 2] (v : K ⊗[k] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0)
    (w : K ⊗[k] M) (hw : ScalarExtension.quadratic (T := K) Q w ≠ 0) :
    (lift b Q w hw).comp (coordinates b Q v hv) =
      QuadraticOrthogonal.reducedSymmetryCoordinates b Q w hw := by
  letI := ring_domain b Q v hv
  rw [coordinates,ReducedCoordinates.factor_natural]
  congr 1
  apply (QuadraticOrthogonal.represented b Q).injective
  rw [QuadraticOrthogonal.represented_natural]
  rw [(QuadraticOrthogonal.represented b Q).apply_symm_apply,point_lift]
  exact ((QuadraticOrthogonal.represented b Q).apply_symm_apply _).symm

/-- Construct ONE domain parameter algebra, its whole symmetry map,
both prescribed evaluations and both K-scalar projection equations. All
geometry and coefficients are outputs, never received certificates. -/
theorem exists_connected_coordinates [CharP k 2] [CharP K 2]
    (v : K ⊗[k] M) (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0)
    (w : K ⊗[k] M) (hw : ScalarExtension.quadratic (T := K) Q w ≠ 0) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R)
      (s : (QuadraticOrthogonal.Ring b Q ⧸ nilradical (QuadraticOrthogonal.Ring b Q)) →ₐ[k] R)
      (a d : R →ₐ[k] K) (scalar : K →ₐ[k] R),
      a.comp s = QuadraticOrthogonal.reducedSymmetryCoordinates b Q v hv ∧
      d.comp s = QuadraticOrthogonal.reducedSymmetryCoordinates b Q w hw ∧
      a.comp scalar = AlgHom.id k K ∧ d.comp scalar = AlgHom.id k K := by
  let R := Ring b Q (K := K)
  letI := ring_domain b Q v hv
  exact ⟨R,inferInstance,inferInstance,inferInstance,coordinates b Q v hv,
    lift b Q v hv,lift b Q w hw,Algebra.algHom k K R,
    coordinates_lift b Q v hv v hv,coordinates_lift b Q v hv w hw,
    lift_scalars b Q v hv,lift_scalars b Q w hw⟩

end LocalDensityMass.QuadraticSymmetryFamily
