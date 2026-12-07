import LocalDensityMass.Foundations.GroupSchemes.GenericIdentityComparison

/-! Formal smoothness at the same generic identity local algebras.
Arbitrary prime localizations are not asserted finitely presented or globally smooth. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorLocalization
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable (F : Type u) [CommRing F] [Algebra A F]

/-- The right-tensor comparison determines its scalar action. -/
def mapAlgebra : Algebra (B ⊗[A] F) (C ⊗[A] F) :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
    (AlgHom.id A F)).toRingHom.toAlgebra

/-- Localization and global generic formal smoothness give the same
left-tensor target formal smoothness, with all scalar actions constructed. -/
theorem formallySmooth (M : Submonoid B) [IsLocalization M C]
    (h : Algebra.FormallySmooth F (B ⊗[A] F)) :
    Algebra.FormallySmooth F (F ⊗[A] C) := by
  let X := B ⊗[A] F
  let Y := C ⊗[A] F
  letI : Algebra X Y := mapAlgebra (B := B) (C := C) F
  letI : IsScalarTower B C Y := inferInstance
  letI : IsScalarTower B X Y := IsScalarTower.of_algebraMap_eq (fun b => by
    change (algebraMap B C b) ⊗ₜ[A] (1 : F) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A F)
        (b ⊗ₜ[A] (1 : F))
    rfl)
  letI : IsScalarTower F X Y := IsScalarTower.of_algebraMap_eq (fun t => by
    change (1 : C) ⊗ₜ[A] t =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A F)
        ((1 : B) ⊗ₜ[A] t)
    simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])
  letI : Algebra.IsPushout B C X Y :=
    Algebra.IsPushout.tensorProduct_tensorProduct A F B C (by
      ext t
      change Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A F)
        ((1 : B) ⊗ₜ[A] t) = (1 : C) ⊗ₜ[A] t
      simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])
  letI : Algebra.IsPushout B X C Y := Algebra.IsPushout.symm inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid X M) Y :=
    (Algebra.isLocalization_iff_isPushout M C).mpr inferInstance
  letI : Algebra.FormallySmooth F X := h
  letI : Algebra.FormallySmooth X Y :=
    Algebra.FormallySmooth.of_isLocalization (Algebra.algebraMapSubmonoid X M)
  letI : Algebra.FormallySmooth F Y := Algebra.FormallySmooth.comp F X Y
  exact Algebra.FormallySmooth.of_equiv (Algebra.TensorProduct.commRight A F C).symm

end LocalDensityMass.TensorLocalization

namespace LocalDensityMass.RationalIdentity
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

/-- Prime localization preserves formal smoothness over the base field. -/
theorem point_formallySmooth (ε : R →ₐ[K] K) [Algebra.FormallySmooth K R] :
    Algebra.FormallySmooth K (PointRing ε) := by
  letI : Algebra.FormallySmooth R (PointRing ε) :=
    Algebra.FormallySmooth.of_isLocalization (pointIdeal ε).primeCompl
  exact Algebra.FormallySmooth.comp K R (PointRing ε)

/-- The essentially finite-type formally smooth point has finite differentials. -/
theorem point_kaehler_finite (ε : R →ₐ[K] K) [Algebra.FormallySmooth K R]
    [Algebra.EssFiniteType K R] : Module.Finite (PointRing ε) Ω[PointRing ε⁄K] := by
  letI := point_formallySmooth ε
  infer_instance

/-- Local finite projective differentials are free; formal smoothness was derived first. -/
theorem point_kaehler_free (ε : R →ₐ[K] K) [Algebra.FormallySmooth K R]
    [Algebra.EssFiniteType K R] : Module.Free (PointRing ε) Ω[PointRing ε⁄K] := by
  letI := point_formallySmooth ε
  letI := point_kaehler_finite ε
  exact Module.free_of_flat_of_isLocalRing

end LocalDensityMass.RationalIdentity

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (F : Type u) [Field F] [Algebra A F]
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The generic ambient identity algebra is formally smooth over F. -/
theorem genericAmbientIdentity_formallySmooth :
    Algebra.FormallySmooth F (GenericAmbientIdentity G a c F ε hε) := by
  letI := genericAmbient_smooth G a c F
  exact RationalIdentity.point_formallySmooth _

/-- Finite-type ambient and prime localization give the noetherian local source. -/
theorem genericAmbientIdentity_noetherian :
    IsNoetherianRing (GenericAmbientIdentity G a c F ε hε) := by
  letI := genericAmbient_smooth G a c F
  letI : IsNoetherianRing (F ⊗[A] Ambient G a c) :=
    Algebra.FiniteType.isNoetherianRing F _
  infer_instance

/-- The minor-open is formally smooth after the same scalar change. -/
theorem generic_formallySmooth
    (h : Algebra.FormallySmooth F (B ⊗[A] F)) :
    Algebra.FormallySmooth F (F ⊗[A] Initial G a c) :=
  TensorLocalization.formallySmooth F
    (Submonoid.powers (quotientMap G a (minorImage G a c))) h

/-- The paper’s proved global generic smoothness gives its identity-local formal smoothness. -/
theorem genericIdentity_formallySmooth
    (h : Algebra.FormallySmooth F (B ⊗[A] F)) :
    Algebra.FormallySmooth F (GenericIdentity G a c F ε hε) := by
  letI := generic_formallySmooth G a c F h
  exact RationalIdentity.point_formallySmooth _

end LocalDensityMass.IdentityJacobianChart
