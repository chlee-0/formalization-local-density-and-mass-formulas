import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme

/-! Whole point transport and the left-centered scalar word. -/
noncomputable section
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  {r : ℕ} (b : Module.Basis (Fin r) A M) (Q : QuadraticForm A M)
variable {T U : Type u} [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]

/-- Whole coordinate specialization determines the entire point specialization. -/
theorem pointMap_eq_of_coordinate_eq (φ : T →ₐ[A] U)
    (f : Ring b Q →ₐ[A] T) (g : Ring b Q →ₐ[A] U)
    (p : pointGroup b Q T) (q : pointGroup b Q U)
    (hp : (represented (T := T) b Q) f = p)
    (hq : (represented (T := U) b Q) g = q) (hf : φ.comp f = g) :
    (pointMap (T := T) (U := U) b Q φ) p = q := by
  rw [← hp, ← represented_natural, hf, hq]

/-- The same point group, scalar map, inverse and product, in left order. -/
def scalarLeftCenteredPoint (φ : T →ₐ[A] U)
    (p : pointGroup b Q T) (q : pointGroup b Q U) : pointGroup b Q U :=
  ((pointMap (T := T) (U := U) b Q φ) p)⁻¹ * q

/-- A true coefficient retraction and whole point specialization give both identity arrays. -/
theorem scalarLeftCenteredPoint_specialization (φ : T →ₐ[A] U) (ψ : U →ₐ[A] T)
    (hψφ : ψ.comp φ = AlgHom.id A T) (p : pointGroup b Q T) (q : pointGroup b Q U)
    (hq : (pointMap (T := U) (U := T) b Q ψ) q = p) :
    (pointMap (T := U) (U := T) b Q ψ) (scalarLeftCenteredPoint b Q φ p q) = 1 := by
  unfold scalarLeftCenteredPoint
  rw [map_mul, map_inv, hq]
  have hbase : (pointMap (T := U) (U := T) b Q ψ)
      ((pointMap (T := T) (U := U) b Q φ) p) = p := by
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext
    · ext j k
      change ψ (φ (p.val.matrix j k)) = p.val.matrix j k
      exact AlgHom.congr_fun hψφ _
    · ext j k
      change ψ (φ (p.val.inverse j k)) = p.val.inverse j k
      exact AlgHom.congr_fun hψφ _
  rw [hbase, inv_mul_cancel]

end LocalDensityMass.QuadraticOrthogonal
