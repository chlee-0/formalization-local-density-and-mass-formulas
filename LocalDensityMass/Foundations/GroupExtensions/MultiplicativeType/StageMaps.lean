import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicTower
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitCoordinates
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange

/-! The affine coordinate maps in (B.3.1) and their adjacent transitions. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R B S T : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]

abbrev ScalarHopfHom (A R B S : Type u) [CommRing A] [CommRing R] [HopfAlgebra A R]
    [CommRing B] [HopfAlgebra A B] [CommRing S] [Algebra A S] :=
  S ⊗[A] R →ₐc[S] S ⊗[A] B

def restrictScalarHom (f : ScalarHopfHom A R B S) : R →ₐ[A] S ⊗[A] B :=
  (AlgHom.liftEquiv A S R (S ⊗[A] B)).symm f.toAlgHom

@[simp] theorem restrictScalarHom_apply (f : ScalarHopfHom A R B S) (r : R) :
    restrictScalarHom f r = f (1 ⊗ₜ[A] r) := rfl

theorem restrictScalarHom_injective :
    Function.Injective (restrictScalarHom (A := A) (R := R) (B := B) (S := S)) := by
  intro f g h
  exact BialgHom.coe_toAlgHom_injective ((AlgHom.liftEquiv A S R _).symm.injective h)

def changeScalarHom (φ : S →ₐ[A] T) (f : ScalarHopfHom A R B S) :
    ScalarHopfHom A R B T := by
  letI : Algebra S T := φ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  exact (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S B T).toBialgHom.comp
    ((Bialgebra.TensorProduct.map (BialgHom.id T T) f).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S R T).symm.toBialgHom)

theorem restrictScalarHom_changeScalarHom (φ : S →ₐ[A] T) (f : ScalarHopfHom A R B S) :
    restrictScalarHom (changeScalarHom φ f) =
      (Algebra.TensorProduct.map φ (AlgHom.id A B)).comp (restrictScalarHom f) := by
  letI : Algebra S T := φ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  apply AlgHom.ext
  intro r
  change (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S B T)
    ((Bialgebra.TensorProduct.map (BialgHom.id T T) f)
      ((TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S R T).symm
        (1 ⊗ₜ[A] r))) = _
  simp only [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
    Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    TensorProduct.baseChangeTowerBialgEquiv_one_tmul, AlgHom.comp_apply, restrictScalarHom_apply]
  rfl

theorem changeScalarHom_comp {U : Type u} [CommRing U] [Algebra A U]
    (ψ : T →ₐ[A] U) (φ : S →ₐ[A] T) (f : ScalarHopfHom A R B S) :
    changeScalarHom ψ (changeScalarHom φ f) = changeScalarHom (ψ.comp φ) f := by
  apply restrictScalarHom_injective
  simp only [restrictScalarHom_changeScalarHom, ← AlgHom.comp_assoc]
  congr 1
  apply Algebra.TensorProduct.ext
  · ext s
    simp
  · ext b
    simp

def scalarHom (f : R →ₐc[A] B) : ScalarHopfHom A R B S :=
  Bialgebra.TensorProduct.map (BialgHom.id S S) f

theorem restrictScalarHom_scalarHom (f : R →ₐc[A] B) :
    restrictScalarHom (scalarHom (S := S) f) =
      Algebra.TensorProduct.includeRight.comp f.toAlgHom := by
  apply AlgHom.ext
  intro r
  simp only [restrictScalarHom_apply, scalarHom, Bialgebra.TensorProduct.map_tmul,
    BialgHom.id_apply, AlgHom.comp_apply]
  rfl

theorem changeScalarHom_scalarHom (φ : S →ₐ[A] T) (f : R →ₐc[A] B) :
    changeScalarHom φ (scalarHom f) = scalarHom f := by
  apply restrictScalarHom_injective
  ext r
  simp only [restrictScalarHom_changeScalarHom, restrictScalarHom_scalarHom, AlgHom.comp_apply]
  change Algebra.TensorProduct.map φ (AlgHom.id A B) (1 ⊗ₜ[A] f r) = 1 ⊗ₜ[A] f r
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

variable (J : Ideal A)

abbrev ScalarStage (n : ℕ) := ScalarHopfHom A R B (Level J n)

abbrev scalarStep (n : ℕ) := changeScalarHom (R := R) (B := B) (transition J n)

abbrev ScalarHopfFamily :=
  Compatible (X := fun n => ScalarStage (R := R) (B := B) J n) (scalarStep J)

def scalarHomLimitMap (f : R →ₐc[A] B) : ScalarHopfFamily (R := R) (B := B) J :=
  ⟨fun _ => scalarHom f, fun n => changeScalarHom_scalarHom (transition J n) f⟩

end LocalDensityMass.Foundations.ConradB35
