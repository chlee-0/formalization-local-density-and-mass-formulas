import LocalDensityMass.LocalDensity.Dyadic.PhysicalIntersection
import LocalDensityMass.Lattice.GramLeftLength

/-! The same Gram shift of the stabilized integral lattice quotient. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A

/-- Gram multiplication on the same full matrix/lattice quotient. -/
def gramShiftQuotientMap :
    ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D)) →ₗ[A]
      ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D)) :=
  (LinearMap.range (L.physicalStableMatrixMap D)).mapQ
    (LinearMap.range (L.physicalDeltaStableMap D)) L.gramLeftMap (by
      rintro X ⟨t,rfl⟩
      exact ⟨t,rfl⟩)

/-- Every representative is multiplied by the integral Gram. -/
theorem gramShiftQuotientMap_mk (X : Matrix (Fin n) (Fin n) A) :
    L.gramShiftQuotientMap D (Submodule.Quotient.mk X)=
      Submodule.Quotient.mk (L.gramLeftMap X) := rfl

/-- Gram injection supplies quotient injection internally. -/
theorem gramShiftQuotientMap_injective :
    Function.Injective (L.gramShiftQuotientMap D) := by
  rw [←LinearMap.ker_eq_bot]
  apply le_antisymm
  · intro q hq
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (L.physicalStableMatrixMap D)) q
    change (Submodule.Quotient.mk (L.gramLeftMap X) :
      (Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D))=0 at hq
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    have h : L.physicalStableMatrixMap D t=X :=
      L.gramLeftMap_injective ht
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨t,h⟩
  · exact bot_le

/-- The literal projection from deltaT to deltaMat quotients. -/
def gramCokernelProjection :
    ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D)) →ₗ[A]
      ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range L.gramLeftMap) :=
  (LinearMap.range (L.physicalDeltaStableMap D)).mapQ
    (LinearMap.range L.gramLeftMap) LinearMap.id (by
      rintro X ⟨t,rfl⟩
      exact ⟨L.physicalStableMatrixMap D t,rfl⟩)

/-- The entire matrix class is unchanged by the cokernel projection. -/
theorem gramCokernelProjection_mk (X : Matrix (Fin n) (Fin n) A) :
    L.gramCokernelProjection D (Submodule.Quotient.mk X)=Submodule.Quotient.mk X := rfl

/-- The quotient representatives give projection surjection internally. -/
theorem gramCokernelProjection_surjective :
    Function.Surjective (L.gramCokernelProjection D) := by
  intro q
  obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range L.gramLeftMap) q
  exact ⟨Submodule.Quotient.mk X,rfl⟩

/-- Same Gram shift and cokernel maps are exact. -/
theorem gramShiftQuotient_exact :
    Function.Exact (L.gramShiftQuotientMap D) (L.gramCokernelProjection D) := by
  apply LinearMap.exact_iff.mpr
  symm
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (L.physicalStableMatrixMap D)) a
    change (Submodule.Quotient.mk (L.gramLeftMap X) :
      (Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range L.gramLeftMap)=0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨X,rfl⟩
  · intro hq
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (L.physicalDeltaStableMap D)) q
    change (Submodule.Quotient.mk X :
      (Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range L.gramLeftMap)=0 at hq
    obtain ⟨Y,hY⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    refine ⟨Submodule.Quotient.mk Y,?_⟩
    rw [L.gramShiftQuotientMap_mk D,hY]
    rfl

/-- The whole matrix quotient lengths satisfy Gram-shift additivity. -/
theorem gramShiftQuotient_length :
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D))=
      Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D))+
      Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range L.gramLeftMap) :=
  Module.length_eq_add_of_exact (L.gramShiftQuotientMap D)
    (L.gramCokernelProjection D) (L.gramShiftQuotientMap_injective D)
    (L.gramCokernelProjection_surjective D) (L.gramShiftQuotient_exact D)

/-- Same source Gram determinant gives the n*v(detGram) shift. -/
theorem gramShiftQuotient_length_value :
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D))=
      Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D))+
        n • IsDiscreteValuationRing.addVal A L.gram.det := by
  rw [L.gramShiftQuotient_length D,L.gramLeftQuotient_length]
end LocalDensityMass.BasedLattice
