import LocalDensityMass.Foundations.FiniteGroups.FiniteTorsionFreeEuclidean
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewLeftDivision
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewSubmoduleFree

/-! Same skew ring;perfection and finite torsion-free module data
are honest generic inputs. Degree/division/domain are derived internally. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewTorsionFree
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u v
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
variable {M : Type v} [AddCommGroup M] [Module (SkewPolynomial k) M]
  [Module.IsTorsionFree (SkewPolynomial k) M]

/-- Milne14.51 torsion-free clause for every finitely generated left module. -/
theorem free [Module.Finite (SkewPolynomial k) M] : Module.Free (SkewPolynomial k) M := by
  letI := FrobeniusSkewSubmoduleFree.nativeNoZeroDivisors (k := k)
  exact FiniteTorsionFreeEuclidean.free FrobeniusSkewDegree.natDegree
    (fun f g hg => FrobeniusSkewLeftDivision.left_division_exists f g hg)

end LocalDensityMass.FrobeniusSkewTorsionFree
