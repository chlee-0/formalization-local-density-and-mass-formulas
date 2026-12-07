import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents

/-! Geometric field points modulo scheme connected components.
Separate left/right schematic translations prove the congruence. No topology
on rational points, joint-continuity assumption, or Pi scheme is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ComponentPointGroup
universe u
variable {K : Type u} [Field K]
attribute [local instance] Over.cartesianMonoidalCategory
variable (G : Over (Spec (CommRingCat.of K))) [GrpObj G]

abbrev Points := 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G

/-- Underlying geometric component class of a field point. -/
def pointClass (p : Points G) : ConnectedComponents G.left :=
  ConnectedComponents.mk (p.left (IsLocalRing.closedPoint K))

/-- Every genuine schematic map preserves equality of component classes. -/
theorem componentClass_map {X Y : Scheme.{u}} (f : X ⟶ Y) {x y : X}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    ConnectedComponents.mk (f x) = ConnectedComponents.mk (f y) := by
  apply ConnectedComponents.coe_eq_coe'.mpr
  apply f.continuous.image_connectedComponent_subset y
  exact ⟨x, ConnectedComponents.coe_eq_coe'.mp h, rfl⟩

/-- Left translation on the group scheme, with the product. -/
def translateLeft (q : Points G) : G ⟶ G := lift (toUnit G ≫ q) (𝟙 G) ≫ MonObj.mul

/-- Right translation on the group scheme, with the product. -/
def translateRight (q : Points G) : G ⟶ G := lift (𝟙 G) (toUnit G ≫ q) ≫ MonObj.mul

theorem translateLeft_point (q p : Points G) : p ≫ translateLeft G q = q * p := by
  simp [translateLeft, comp_lift_assoc, Hom.mul_def]

theorem translateRight_point (q p : Points G) : p ≫ translateRight G q = p * q := by
  simp [translateRight, comp_lift_assoc, Hom.mul_def]

/-- Separate left/right translations give multiplicative compatibility.
No product topology or component multiplication certificate is used. -/
theorem pointClass_mul {p p' q q' : Points G}
    (hp : pointClass G p = pointClass G p') (hq : pointClass G q = pointClass G q') :
    pointClass G (p * q) = pointClass G (p' * q') := by
  have h₁ := componentClass_map (translateRight G q).left hp
  have h₂ := componentClass_map (translateLeft G p').left hq
  have hr (p : Points G) : (translateRight G q).left (p.left (IsLocalRing.closedPoint K)) =
      (p * q).left (IsLocalRing.closedPoint K) := by
    exact congrArg (fun f : Points G => f.left (IsLocalRing.closedPoint K))
      (translateRight_point G q p)
  have hl (q : Points G) : (translateLeft G p').left (q.left (IsLocalRing.closedPoint K)) =
      (p' * q).left (IsLocalRing.closedPoint K) := by
    exact congrArg (fun f : Points G => f.left (IsLocalRing.closedPoint K))
      (translateLeft_point G p' q)
  change ConnectedComponents.mk _ = ConnectedComponents.mk _ at h₁ h₂
  rw [hr, hr] at h₁
  rw [hl, hl] at h₂
  exact h₁.trans h₂

/-- The genuine group congruence is literal equality of geometric components. -/
def congruence : Con (Points G) where
  r p q := pointClass G p = pointClass G q
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  mul' := pointClass_mul G

/-- Field-point component group, constructed rather than assumed. -/
abbrev Group := (congruence G).Quotient

/-- The group homomorphism from geometric field points to components. -/
def projection : Points G →* Group G := (congruence G).mk'

/-- The quotient remembers precisely the topological component class. -/
def classes : Group G → ConnectedComponents G.left :=
  Quotient.lift (pointClass G) (fun _ _ h => h)

theorem classes_projection (p : Points G) : classes G (projection G p) = pointClass G p := rfl

theorem projection_eq_iff (p q : Points G) : projection G p = projection G q ↔
    pointClass G p = pointClass G q := (congruence G).eq

theorem classes_injective : Function.Injective (classes G) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  exact (projection_eq_iff G p q).mpr h

/-- Every component contains a closed, hence rational, point over an
algebraically closed field. No rational-point coverage certificate is supplied. -/
theorem classes_surjective [IsAlgClosed K] [LocallyOfFiniteType G.hom] :
    Function.Surjective (classes G) := by
  let f : G.left ⟶ Spec (CommRingCat.of K) := G.hom
  letI : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace f
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (connectedComponent_nonempty (x := x)) isClosed_connectedComponent.isLocallyClosed
  let p : Points G := Over.homMk _ ((pointEquivClosedPoint G.hom).symm ⟨y, hyc⟩).2
  have hp : p.left (IsLocalRing.closedPoint K) = y := by
    change pointOfClosedPoint G.hom y hyc (IsLocalRing.closedPoint K) = y
    exact pointOfClosedPoint_apply G.hom y hyc (IsLocalRing.closedPoint K)
  refine ⟨projection G p, ?_⟩
  rw [classes_projection, pointClass, hp]
  exact ConnectedComponents.coe_eq_coe'.mpr hy

/-- The field-point group and topological components agree. -/
def classesEquiv [IsAlgClosed K] [LocallyOfFiniteType G.hom] :
    Group G ≃ ConnectedComponents G.left :=
  Equiv.ofBijective (classes G) ⟨classes_injective G, classes_surjective G⟩

/-- Noetherian group schemes have finite field-point component groups. -/
theorem finite [TopologicalSpace.NoetherianSpace G.left] : Finite (Group G) := by
  letI := LocalDensityMass.scheme_connectedComponents_finite G.left
  exact Finite.of_injective (classes G) (classes_injective G)

end LocalDensityMass.ComponentPointGroup
