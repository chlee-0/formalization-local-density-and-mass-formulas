import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme

/-! Whole coordinate transport through the quadratic representation. -/
noncomputable section
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
    {r : ℕ} (b : Module.Basis (Fin r) A M) (Q : QuadraticForm A M)
variable {T U : Type u} [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]

/-- An entire point equality determines the entire coordinate-map equality. -/
theorem coordinates_map_of_pointMap_eq (φ : T →ₐ[A] U)
    (p : pointGroup b Q T) (p' : pointGroup b Q U)
    (hp : (pointMap (A := A) (M := M) (T := T) (U := U) b Q φ).toFun p = p') :
    φ.comp ((represented (T := T) b Q).symm p) =
      (represented (T := U) b Q).symm p' := by
  apply (represented (T := U) b Q).injective
  rw [represented_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hp

end LocalDensityMass.QuadraticOrthogonal
