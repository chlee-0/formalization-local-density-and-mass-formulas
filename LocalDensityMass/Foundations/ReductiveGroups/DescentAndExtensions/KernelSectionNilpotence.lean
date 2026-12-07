import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import LocalDensityMass.Foundations.Unipotence.UnitriangularSchemeNilpotence
import Mathlib.GroupTheory.Nilpotent

/-! # Unitriangular kernel and central section give nilpotence (background for Milne 17.61(a))

The nilpotence criterion is characteristic-free.

* `retraction`, `isNilpotent_of_centralSection` (group theory): if `q : P →* Q` has a homomorphic
 section `s` with central image, then `b ↦ b * (s (q b))⁻¹` is a homomorphism onto `ker q` whose
 kernel is central, so nilpotence of `ker q` gives nilpotence of `P`.
* `kernel_points_lowerCentralSeries`, `ker_pointHom_isNilpotent`: if the whole scheme kernel of a group
 map `q : G ⟶ D` has a closed group embedding into `Unitriangular.object k N`, then its point groups,
 and the kernels of the point maps of `q`, are nilpotent on every test.
* `points_isNilpotent`: if moreover `q` has a central homomorphic section on the points over a test
 `X`, then the point group `X ⟶ G` is nilpotent. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelSectionNilpotence

universe u

section Group

variable {P Q : Type*} [Group P] [Group Q]

/-- The retraction `b ↦ b * (s (q b))⁻¹` onto `ker q`, a homomorphism when `s` has central image. -/
def retraction (q : P →* Q) (s : Q →* P) (hs : ∀ y, q (s y) = y)
    (hcent : ∀ y x, Commute (s y) x) : P →* q.ker where
  toFun b := ⟨b * (s (q b))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
    have hc := ((hcent (q a) (b * (s (q b))⁻¹)).inv_left).eq
    calc a * b * ((s (q b))⁻¹ * (s (q a))⁻¹)
        = a * ((b * (s (q b))⁻¹) * (s (q a))⁻¹) := by simp only [mul_assoc]
      _ = a * ((s (q a))⁻¹ * (b * (s (q b))⁻¹)) := by rw [hc]
      _ = a * (s (q a))⁻¹ * (b * (s (q b))⁻¹) := by simp only [mul_assoc]

/-- **A central homomorphic section with nilpotent kernel gives a nilpotent group.** -/
theorem isNilpotent_of_centralSection (q : P →* Q) (s : Q →* P) (hs : ∀ y, q (s y) = y)
    (hcent : ∀ y x, Commute (s y) x) (hker : Group.IsNilpotent q.ker) : Group.IsNilpotent P := by
  have := hker
  refine Subgroup.isNilpotent_of_ker_le_center (retraction q s hs hcent) ?_
  intro b hb
  have h : b * (s (q b))⁻¹ = 1 := congrArg Subtype.val hb
  have hb' : b = s (q b) := mul_inv_eq_one.mp h
  rw [Subgroup.mem_center_iff]
  intro x
  rw [hb']
  exact ((hcent (q b) x).eq).symm

end Group

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q] {N : ℕ}

local instance kernelSectionKernelGroup : GrpObj (GroupSchemeKernel.object q) :=
  GroupSchemeKernel.groupObject q
local instance kernelSectionUTGroup : GrpObj (Unitriangular.object k N) :=
  Unitriangular.groupObject k N

/-- The point groups of the whole scheme kernel have lower central series `⊥` at `N` on every test. -/
theorem kernel_points_lowerCentralSeries (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N)
    [IsMonHom f] [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k))) :
    (⊤ : Subgroup (X ⟶ GroupSchemeKernel.object q)).lowerCentralSeries N = ⊥ :=
  Unitriangular.embedding_lowerCentralSeries_dim (GroupSchemeKernel.object q) N f X

/-- The kernel of the point map of `q` is nilpotent on every test. -/
theorem ker_pointHom_isNilpotent (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N)
    [IsMonHom f] [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k))) :
    Group.IsNilpotent (GroupSchemeKernel.pointHom q X).ker := by
  have h : Group.IsNilpotent (X ⟶ GroupSchemeKernel.object q) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N, kernel_points_lowerCentralSeries q f X⟩
  exact Group.nilpotent_of_mulEquiv (GroupSchemeKernel.pointsMulEquiv q X)

/-- **Nilpotent point groups**: a closed unitriangular embedding of the whole scheme kernel of `q` and a
central homomorphic section of the point map of `q` over `X` make `X ⟶ G` nilpotent. -/
theorem points_isNilpotent (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N)
    [IsMonHom f] [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k)))
    (s : (X ⟶ D) →* (X ⟶ G)) (hs : ∀ y, s y ≫ q = y) (hcent : ∀ y x, Commute (s y) x) :
    Group.IsNilpotent (X ⟶ G) :=
  isNilpotent_of_centralSection (GroupSchemeKernel.pointHom q X) s hs hcent
    (ker_pointHom_isNilpotent q f X)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelSectionNilpotence
