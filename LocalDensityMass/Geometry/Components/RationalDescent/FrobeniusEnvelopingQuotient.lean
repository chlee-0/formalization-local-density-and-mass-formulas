import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.CharP.Frobenius

/-! Semilinear quotient and its whole restricted-enveloping map.
Only the given invariant linear submodule is quotiented. No finite closure. -/
noncomputable section
namespace LocalDensityMass.FrobeniusEnvelopingQuotient
open FrobeniusEnvelopingAlgebra
universe u
variable {k M : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)

def semilinear : M →ₛₗ[_root_.frobenius k 2] M where
  toFun := F
  map_add' := F.map_add
  map_smul' := hF

variable (N : Submodule k M) (hN : ∀ m ∈ N, F m ∈ N)

def quotientF : (M ⧸ N) →+ (M ⧸ N) :=
  (N.mapQ N (semilinear F hF) (fun m hm => hN m hm)).toAddMonoidHom

theorem quotientF_mkQ (m : M) : quotientF F hF N hN (N.mkQ m) = N.mkQ (F m) := rfl

theorem quotientF_smul (c : k) (m : M ⧸ N) :
    quotientF F hF N hN (c • m) = c^2 • quotientF F hF N hN m := by
  obtain ⟨x,rfl⟩ := N.mkQ_surjective m
  rw [← map_smul,quotientF_mkQ,quotientF_mkQ,hF,map_smul]

def map : Coordinate k M F →ₐ[k] Coordinate k (M ⧸ N) (quotientF F hF N hN) :=
  lift F ((generator k (M ⧸ N) (quotientF F hF N hN)).comp N.mkQ) (fun m => by
    change generator k (M ⧸ N) (quotientF F hF N hN) (N.mkQ (F m)) =
      generator k (M ⧸ N) (quotientF F hF N hN) (N.mkQ m)^2
    rw [← quotientF_mkQ]
    exact generator_frobenius k _ _ _)

theorem map_generator (m : M) :
    map F hF N hN (generator k M F m) =
      generator k (M ⧸ N) (quotientF F hF N hN) (N.mkQ m) :=
  lift_generator F _ _ m

end LocalDensityMass.FrobeniusEnvelopingQuotient
