import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCoordinates

/-! Complete generic quadratic isometry point providers, with their
contexts and proofs; later source wrappers retain all imports. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal
variable {k M T : Type u} [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [CommRing T] [Algebra k T] {r : ℕ}
  (b : Basis (Fin r) k M) (Q : QuadraticForm k M)

/-- The true whole quadratic isometry supplies both inverse matrix arrays. -/
def isometryPoint (e : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
    (ScalarExtension.quadratic (T := T) Q)) : pointGroup b Q T :=
  (pointsOrthogonalEquiv b Q T).symm ⟨e.toLinearEquiv, e.map_app'⟩

/-- Every forward matrix coefficient is the isometry coordinate. -/
theorem isometryPoint_matrix (e : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
    (ScalarExtension.quadratic (T := T) Q)) :
    (isometryPoint b Q e).val.matrix =
      LinearMap.toMatrix (b.baseChange T) (b.baseChange T) e.toLinearEquiv.toLinearMap := rfl

/-- Every inverse matrix coefficient is the inverse isometry coordinate. -/
theorem isometryPoint_inverse (e : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
    (ScalarExtension.quadratic (T := T) Q)) :
    (isometryPoint b Q e).val.inverse =
      LinearMap.toMatrix (b.baseChange T) (b.baseChange T) e.toLinearEquiv.symm.toLinearMap := rfl

end LocalDensityMass.QuadraticOrthogonal
