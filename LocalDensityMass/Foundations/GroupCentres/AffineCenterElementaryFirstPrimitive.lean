import LocalDensityMass.Foundations.HopfAlgebras.UnitriangularFirstPrimitive
import LocalDensityMass.Geometry.Components.RationalDescent.AffineCenterElementaryFrobenius
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentUnitriangularEmbedding
import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerPositivity
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacters
import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Smoothening.AffineHopf

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance firstPrimitiveSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance firstPrimitiveSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

local instance firstPrimitiveGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance firstPrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance firstPrimitiveOwnHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G

local instance firstPrimitiveGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- Inclusion and unitriangular embedding,through both Gamma iso directions. -/
theorem centralElementaryGamma_unitriangular :
    ∃ N : ℕ, ∃ f : AffineEtaleReduction.affine (A := κ)
      (centralElementaryGamma G) ⟶ Unitriangular.object κ N,
      IsClosedImmersion f.left ∧ (letI := Unitriangular.groupObject κ N; IsMonHom f) := by
  obtain ⟨N,g,hg,hmon⟩ := (SchemeLinear.closed_unitriangular_embedding_of_unipotent κ G hG)
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hmon
  let j := centralElementaryInclusion G
  letI : IsClosedImmersion j.left := centralElementaryInclusion_closed G
  letI : IsMonHom j := centralElementaryInclusion_isMonHom G
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom e.inv := (centralElementaryGamma_group_iso G).2
  refine ⟨N,e.inv ≫ j ≫ g,?_,?_⟩
  · change IsClosedImmersion (_ ≫ _ ≫ _)
    infer_instance
  · infer_instance

variable [Smooth G.hom]
  [hconn : ConnectedSpace (geometricCoordinateObject G (AlgebraicClosure κ)).left]
include hconn

 theorem centralElementaryGamma_identity_ne_one
    (hU : 0 < topologicalKrullDim (G).left) :
    (𝟙 (AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G))) ≠ 1 := by
  intro h
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom e.inv := (centralElementaryGamma_group_iso G).2
  have he := congrArg (fun p => e.hom ≫ p ≫ e.inv) h
  apply centralElementary_identity_ne_one G hG (hconn := hconn) hU
  simpa only [Category.id_comp,Iso.hom_inv_id,MonObj.comp_one,MonObj.one_comp] using he

/-- Same constructed E produces a nonzero primitive;none is supplied as a premise. -/
theorem centralElementaryGamma_exists_nonzero_primitive
    (hU : 0 < topologicalKrullDim (G).left) :
    ∃ r : centralElementaryGamma G, r ≠ 0 ∧ Bialgebra.IsPrimitiveElem κ r := by
  obtain ⟨N,f,hclosed,hmon⟩ := centralElementaryGamma_unitriangular G hG
  letI := Unitriangular.groupObject κ N
  letI := hmon
  letI := hclosed
  letI : Mono f := Over.mono_of_mono_left _
  exact Unitriangular.exists_nonzero_primitive _ f
    (centralElementaryGamma_identity_ne_one G hG (hconn := hconn) hU)

 theorem centralPrimitives_exists_nonzero
    (hU : 0 < topologicalKrullDim (G).left) :
    ∃ r : centralPrimitives G, r ≠ 0 := by
  obtain ⟨r,hr,hp⟩ := centralElementaryGamma_exists_nonzero_primitive G hG (hconn := hconn) hU
  refine ⟨⟨r,hp⟩,?_⟩
  intro h
  exact hr (congrArg Subtype.val h)

/-- Group character differs from the zero-coordinate map. -/
theorem central_exists_nonzero_character
    (hU : 0 < topologicalKrullDim (G).left) :
    ∃ r : centralElementaryGamma G, r ≠ 0 ∧
      IsMonHom (centralPrimitiveMap G r) ∧
      centralPrimitiveMap G r ≠ centralPrimitiveMap G 0 := by
  obtain ⟨r,hr,hp⟩ := centralElementaryGamma_exists_nonzero_primitive G hG (hconn := hconn) hU
  exact ⟨r,hr,centralPrimitiveMap_isMonHom G r hp,
    fun h => hr (centralPrimitiveMap_injective G h)⟩

end LocalDensityMass.AffineCenter
