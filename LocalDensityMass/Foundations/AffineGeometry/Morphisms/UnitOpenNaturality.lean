import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UnitOpen

/-! Scalar maps and the natural point dictionary of the unit open. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  {R S : Type u} [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Restrict the same unitization scalar map to its fst1 monoid. -/
def unitMonoidScalarMap (f : R →ₐ[A] S) :
    L.unitMonoid D R →* L.unitMonoid D S where
  toFun g := ⟨L.unitizationScalarMap D f g.val,by
    change f g.val.fst=1
    rw [g.property,map_one]⟩
  map_one' := Subtype.ext ((L.unitizationScalarMap D f).map_one)
  map_mul' g h := Subtype.ext ((L.unitizationScalarMap D f).map_mul g.val h.val)

/-- Its whole unitization value is exactly the direct scalar image. -/
theorem unitMonoidScalarMap_val (f : R →ₐ[A] S) (g : L.unitMonoid D R) :
    (L.unitMonoidScalarMap D f g).val=L.unitizationScalarMap D f g.val := rfl

/-- Entire affine coordinates are natural in the monoid, not a matrix quotient. -/
theorem unitMonoidScalarMap_coordinates (f : R →ₐ[A] S)
    (x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R) :
    L.unitMonoidScalarMap D f (L.unitCoordinatesEquiv D R x)=
      L.unitCoordinatesEquiv D S (fun i => f (x i)) := by
  apply Subtype.ext
  exact L.unitCoordinates_natural D R f x

/-- Direct units map on the same formal group;both stored inverse components remain. -/
def stableTensorUnitScalarMap (f : R →ₐ[A] S) :
    L.stableTensorUnits D R →* L.stableTensorUnits D S :=
  Units.map (L.unitMonoidScalarMap D f)

/-- The entire monoid value is preserved by this direct units map. -/
theorem stableTensorUnitScalarMap_val (f : R →ₐ[A] S)
    (g : L.stableTensorUnits D R) :
    (L.stableTensorUnitScalarMap D f g).val=L.unitMonoidScalarMap D f g.val := rfl

/-- The image of the same inverse is the inverse of the image. -/
theorem stableTensorUnitScalarMap_inv (f : R →ₐ[A] S)
    (g : L.stableTensorUnits D R) :
    L.stableTensorUnitScalarMap D f (g⁻¹)=(L.stableTensorUnitScalarMap D f g)⁻¹ :=
  map_inv (L.stableTensorUnitScalarMap D f) g

/-- The principal-open point dictionary commutes with every A-algebra map. -/
theorem unitOpenPointEquiv_natural (f : R →ₐ[A] S)
    (g : L.unitOpenRing D →ₐ[A] R) :
    L.unitOpenPointEquiv D S (f.comp g)=
      L.stableTensorUnitScalarMap D f (L.unitOpenPointEquiv D R g) := by
  apply Units.ext
  change (L.unitOpenPointEquiv D S (f.comp g)).val=
    L.unitMonoidScalarMap D f (L.unitOpenPointEquiv D R g).val
  rw [L.unitOpenPointEquiv_val D S,L.unitOpenPointEquiv_val D R,
    L.unitMonoidScalarMap_coordinates D f]
  rfl
end LocalDensityMass.BasedLattice
