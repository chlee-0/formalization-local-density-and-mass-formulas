import LocalDensityMass.Foundations.GroupCentres.IdentityCenterUnipotence
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnitriangular
import LocalDensityMass.Foundations.Unipotence.UnitriangularSchemeNilpotence

/-! Same U⁰ and its reduced connected centre share ONE finite
central-series bound on every scheme test,derived from embedding.
This proves point-group nilpotence, not centre positive dimension or central Ga. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)


local instance uniformSourceGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance uniformSourceCentreGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm

/-- ONE finite embedding supplies a common uniform lower-central bound
for same U⁰ and same constructed centre over every scheme test. -/
theorem identityAndCenter_uniform_lowerCentralSeries :
    ∃ N : ℕ,
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        (⊤ : Subgroup (X ⟶ L.reducedKernelIdentityObject D m hm)).lowerCentralSeries N = ⊥) ∧
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        (⊤ : Subgroup (X ⟶ L.identityConnectedCenterObject D m hm)).lowerCentralSeries N = ⊥) := by
  obtain ⟨N,f,hf,hg⟩ := L.reducedKernelIdentity_unitriangular D m hm
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hf
  let j := L.identityConnectedCenterInclusion D m hm
  letI : IsMonHom j := L.identityConnectedCenterInclusion_isMonHom D m hm
  letI : IsClosedImmersion j.left := L.identityConnectedCenterInclusion_closed D m hm
  letI : IsMonHom (j ≫ f) := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j ≫ f).left := by
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  exact ⟨N,Unitriangular.embedding_lowerCentralSeries_dim _ N f,
    Unitriangular.embedding_lowerCentralSeries_dim _ N (j ≫ f)⟩

/-- The same finite bound reaches both upper central series. -/
theorem identityAndCenter_uniform_upperCentralSeries :
    ∃ N : ℕ,
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        Subgroup.upperCentralSeries (X ⟶ L.reducedKernelIdentityObject D m hm) N = ⊤) ∧
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        Subgroup.upperCentralSeries (X ⟶ L.identityConnectedCenterObject D m hm) N = ⊤) := by
  obtain ⟨N,hU,hC⟩ := L.identityAndCenter_uniform_lowerCentralSeries D m hm
  exact ⟨N,fun X => Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp (hU X),
    fun X => Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp (hC X)⟩

theorem reducedKernelIdentityPointGroups_nilpotent
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group.IsNilpotent (X ⟶ L.reducedKernelIdentityObject D m hm) := by
  obtain ⟨N,hU,_⟩ := L.identityAndCenter_uniform_lowerCentralSeries D m hm
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N,hU X⟩

theorem identityConnectedCenterPointGroups_nilpotent
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group.IsNilpotent (X ⟶ L.identityConnectedCenterObject D m hm) := by
  obtain ⟨N,_,hC⟩ := L.identityAndCenter_uniform_lowerCentralSeries D m hm
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N,hC X⟩
end LocalDensityMass.BasedLattice
