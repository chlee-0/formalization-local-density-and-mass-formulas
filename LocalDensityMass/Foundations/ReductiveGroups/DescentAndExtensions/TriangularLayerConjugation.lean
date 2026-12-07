import LocalDensityMass.Foundations.Unipotence.TriangularLeadingSeriesFactor
import LocalDensityMass.Foundations.Representations.LeadingActionDescent
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerConjugationReflection

/-! # The inverse-right conjugation law of a triangular layer (background for Milne 17.61)

Data: `TriangularLeadingSeriesFactor` data (Field/IsAlgClosed `k`, affine smooth `G`,
group map `q : G ⟶ affine B`, closed `f : U ⟶ UT_N` with `ht`/`hf`) and a series step `i → i+1` that is a
cut: `node i = stage f d (ij :: cs)` and `node (i+1) = stage f d cs` (`node_label`).
With `Q0 = G/J0`, `Q1 = G/J1`, a hom `a : Q0 ⟶ Q1` with `p0 ≫ a = p1`, and `N = ker a`:

* `ratio`: the regular map `χ_J / χ_I : G ⟶ Ga` (`I = ij.1`, `J = ij.2`), `ratio_tests`.
* `weight`: its descent to `Q1`; `weight_triangle : p1 ≫ weight = ratio` (the weight along `π ≫ p`).
* `stage_layer`: on the cut stage, the leading coordinate `l`, its group law, `step ≫ l = 1`, the
 inverse-right conjugation `cG` with its word, and the value law
 `val (cG ≫ l) = val (fst ≫ ratio) * val (snd ≫ l)` from `coordinate_conjugation` at `g⁻¹`.
* `layer_hconj`: the UNIQUE layer coordinate `jN : N ⟶ Ga` with the leading-coordinate comparison on
 every test (`t ≫ jN = l` at the universal point); `jN` is a group map; and layer covariance's exact inverse-right
 `hconj` with weight `a ≫ weight` on every scheme test, through `hconj_of_cover`.
 `hG` is proved inside.

The intersection is taken on the
intersection object `(LeadingIntersection.stage f d cs).object`, which is object field of
`LeadingGlobal.stage f d cs` (its inclusion is `(LeadingIntersection.stage f d cs).inclusion ≫
Preimage.inclusion f d`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TriangularLayer

universe u

attribute [local instance] Over.cartesianMonoidalCategory

section Ratio

variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]

local instance layerKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) :=
  GroupSchemeKernel.groupObject (k := k) q
local instance layerKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) :=
  GroupSchemeKernel.inclusion_isMonHom (k := k) q

variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)

local instance layerUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion (k := k) q))

omit [IsMonHom f] in
include hf in
/-- Points of the unipotent kernel have unit diagonal on every scheme test. -/
theorem unit_diagonal (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ GroupSchemeKernel.object (k := k) q) (K : Fin N) :
    (TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion (k := k) q)).matrix K K = 1 := by
  rw [← hf X x, (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).property.1 K K le_rfl,
    Matrix.one_apply_eq]

omit [IsMonHom f] in
include hf in
/-- The diagonal unit of a kernel point is one. -/
theorem diagonal_unit (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ GroupSchemeKernel.object (k := k) q) (K : Fin N) :
    TriangularCharacters.diagonal G b c ρ ht X (x ≫ GroupSchemeKernel.inclusion (k := k) q) K = 1 :=
  Units.ext ((TriangularCharacters.diagonal_val G b c ρ ht X _ K).trans
    (unit_diagonal q b c ρ f hf X x K))

/-- **The ratio character** `χ_J / χ_I` as a regular `Ga`-valued map on `G`. -/
def ratio (I J : Fin N) : G ⟶ AdditiveGroupScheme.object k :=
  TwistedDefect.pt G ((TriangularCharacters.diagonal G b c ρ ht G (𝟙 G) J).val *
    ((TriangularCharacters.diagonal G b c ρ ht G (𝟙 G) I)⁻¹).val)

/-- The ratio on every scheme test, as the same diagonal units. -/
theorem ratio_diagonal (I J : Fin N) (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) :
    TwistedDefect.val (g ≫ ratio b c ρ ht I J) =
      (TriangularCharacters.diagonal G b c ρ ht X g J).val *
        ((TriangularCharacters.diagonal G b c ρ ht X g I)⁻¹).val := by
  have hJ : (TriangularCharacters.diagonal G b c ρ ht X g J).val =
      NaiveOrthogonal.globalPullback g (TriangularCharacters.diagonal G b c ρ ht G (𝟙 G) J).val := by
    have h := TriangularCharacters.diagonal_precompose G b c ρ ht g (𝟙 G) J
    rw [Category.comp_id] at h
    rw [h]
    rfl
  have hI : ((TriangularCharacters.diagonal G b c ρ ht X g I)⁻¹).val =
      NaiveOrthogonal.globalPullback g ((TriangularCharacters.diagonal G b c ρ ht G (𝟙 G) I)⁻¹).val := by
    have h := TriangularCharacters.diagonal_precompose G b c ρ ht g (𝟙 G) I
    rw [Category.comp_id] at h
    rw [h, ← map_inv]
    rfl
  rw [TwistedDefect.val_comp, ratio, TwistedDefect.val_pt, map_mul, hJ, hI]

/-- The ratio on every scheme test, as the same arrays: `matrix J J * inverse I I`. -/
theorem ratio_tests (I J : Fin N) (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G) :
    TwistedDefect.val (g ≫ ratio b c ρ ht I J) =
      (TriangularCharacters.arrays G b c ρ X g).matrix J J *
        (TriangularCharacters.arrays G b c ρ X g).inverse I I := by
  rw [ratio_diagonal, TriangularCharacters.diagonal_val, TriangularCharacters.diagonal_inverse]

omit [IsMonHom f] in
include hf in
/-- The ratio is invariant under right translation by every map into the unipotent kernel. -/
theorem ratio_invariant {H : Over (NaiveOrthogonal.Base (A := k))}
    (s : H ⟶ GroupSchemeKernel.object (k := k) q) (I J : Fin N) :
    RightInvariantAffine.action (s ≫ GroupSchemeKernel.inclusion (k := k) q) ≫ ratio b c ρ ht I J =
      fst G H ≫ ratio b c ρ ht I J := by
  apply TwistedDefect.val_injective
  rw [ratio_diagonal, ratio_diagonal, RightInvariantAffine.action, map_mul, Pi.mul_apply,
    Pi.mul_apply, ← Category.assoc (snd G H) s, diagonal_unit q b c ρ ht f hf,
    diagonal_unit q b c ρ ht f hf, mul_one, mul_one]

/-- **The weight**: the ratio descended to the quotient by a kernel subgroup. -/
def weight {H : Over (NaiveOrthogonal.Base (A := k))}
    (s : H ⟶ GroupSchemeKernel.object (k := k) q) (I J : Fin N) :
    RightInvariantAffine.object (s ≫ GroupSchemeKernel.inclusion (k := k) q) ⟶
      AdditiveGroupScheme.object k :=
  RightInvariantAffine.factor (s ≫ GroupSchemeKernel.inclusion (k := k) q) (ratio b c ρ ht I J)
    (ratio_invariant q b c ρ ht f hf s I J)

/-- The weight along the projection is the ratio, as a whole regular map. -/
theorem weight_triangle {H : Over (NaiveOrthogonal.Base (A := k))}
    (s : H ⟶ GroupSchemeKernel.object (k := k) q) (I J : Fin N) :
    RightInvariantAffine.projection (s ≫ GroupSchemeKernel.inclusion (k := k) q) ≫
      weight q b c ρ ht f hf s I J = ratio b c ρ ht I J :=
  RightInvariantAffine.factor_triangle _ _ _

end Ratio

section Stage

variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]

local instance stageKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) :=
  GroupSchemeKernel.groupObject (k := k) q
local instance stageKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) :=
  GroupSchemeKernel.inclusion_isMonHom (k := k) q

variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)

local instance stageUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion (k := k) q))
  (d : ℕ)

local instance stageDepthGroup : GrpObj (Unitriangular.Depth.object k N d) :=
  Unitriangular.Depth.groupObject k N d
local instance stageDepthHom : IsMonHom (Unitriangular.Depth.inclusion k N d) :=
  Unitriangular.Depth.inclusion_isMonHom k N d
local instance stageDepthClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left :=
  Unitriangular.Depth.inclusion_closed k N d
local instance stageDepthMono : Mono (Unitriangular.Depth.inclusion k N d) :=
  Over.mono_of_mono_left _
local instance stagePreimageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageClosed :
    IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageMono : Mono (Unitriangular.Preimage.inclusion (k := k) f d) :=
  Over.mono_of_mono_left _
local instance stageGaGroup : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable (cs : List {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})
  (ij : {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})

local notation "LJ" => Unitriangular.Preimage.LeadingIntersection.stage f d cs

local instance stageIntersectionGroup : GrpObj (LJ).object := (LJ).group
local instance stageIntersectionHom : IsMonHom (LJ).inclusion := (LJ).isMonHom
local instance stageIntersectionClosed : IsClosedImmersion (LJ).inclusion.left := (LJ).closed
local instance stageIntersectionMono : Mono (LJ).inclusion := Over.mono_of_mono_left _

/-- The leading coordinate `ij` on the same stage object. The object of `LeadingGlobal.stage f d cs` is LITERALLY `(LeadingIntersection.stage f d cs).object` and its inclusion
is `(LeadingIntersection.stage f d cs).inclusion ≫ Preimage.inclusion f d`; every internal statement
below is typed on that object, and the stage record enters only through `stage_layer`. -/
def coordinate : (LJ).object ⟶ AdditiveGroupScheme.object k :=
  (LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2

/-- The coordinate is a group map for the stage's group. -/
theorem coordinate_isMonHom : IsMonHom (coordinate q f d cs ij) := by
  letI := Unitriangular.Preimage.Leading.isMonHom f d ij.val.1 ij.val.2 ij.property
  exact CategoryTheory.instIsMonHomComp (LJ).inclusion
    (Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)

/-- The coordinate kills the next cut stage `stage f d (ij :: cs)` (any copy `S0` of it). -/
theorem coordinate_cut (S0 : WholeCharacterIntersection.Stage (GroupSchemeKernel.object (k := k) q))
    (hS0 : S0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (s : S0.object ⟶ (LJ).object)
    (hs : s ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) = S0.inclusion) :
    s ≫ coordinate q f d cs ij = 1 := by
  subst hS0
  have : Mono (Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).inclusion := by
    have := (Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).closed
    exact Over.mono_of_mono_left _
  -- The same object: the identity of the next intersection stage, typed from the global record.
  let t : (Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs)).object ⟶
      (Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).object := 𝟙 _
  have ht : t ≫ ((Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).inclusion ≫
      Unitriangular.Preimage.inclusion (k := k) f d) =
      (Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs)).inclusion :=
    Category.id_comp _
  have hx : s ≫ (LJ).inclusion =
      t ≫ (Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).inclusion := by
    apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f d)).mp
    rw [Category.assoc, Category.assoc, ht]
    exact hs
  have hz := (Unitriangular.Preimage.LeadingIntersection.unique_lift f d (ij :: cs) _
    (s ≫ (LJ).inclusion)).mp ⟨t, hx.symm, fun y hy =>
      (cancel_mono (Unitriangular.Preimage.LeadingIntersection.stage f d (ij :: cs)).inclusion).mp
        (hy.trans hx)⟩
  rw [coordinate, ← Category.assoc]
  exact hz ij (List.mem_cons.mpr (Or.inl rfl))

/-- Stage points with the same ambient image have the same coordinate. -/
theorem coordinate_points (X : Over (NaiveOrthogonal.Base (A := k))) (x y : X ⟶ (LJ).object)
    (hxy : x ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) =
      y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d)) :
    x ≫ coordinate q f d cs ij =
      y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2) := by
  have hy : x = y := by
    apply (cancel_mono (LJ).inclusion).mp
    apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f d)).mp
    simpa only [Category.assoc] using hxy
  rw [hy]
  rfl

/-- The inverse-right conjugation on the stage, `(g, x) ↦ g⁻¹ x g`, from left conjugation. -/
def rightConjugation : G ⊗ (LJ).object ⟶ (LJ).object :=
  lift (fst G (LJ).object)⁻¹ (snd G (LJ).object) ≫
    TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs

/-- Its literal word in the ambient group: `fst⁻¹ * ((snd ≫ incl) * fst)`. -/
theorem rightConjugation_word :
    rightConjugation q b c ρ ht f hf d cs ≫ (((LJ).inclusion ≫
      Unitriangular.Preimage.inclusion (k := k) f d) ≫ GroupSchemeKernel.inclusion (k := k) q) =
      (fst G (LJ).object)⁻¹ * ((snd G (LJ).object ≫ (((LJ).inclusion ≫
        Unitriangular.Preimage.inclusion (k := k) f d) ≫ GroupSchemeKernel.inclusion (k := k) q)) *
          fst G (LJ).object) := by
  have h1 := TriangularLeadingAction.conjugation_tests q b c ρ ht f hf d cs (G ⊗ (LJ).object)
    (fst G (LJ).object)⁻¹ (snd G (LJ).object)
  have h2 := TriangularKernelDepth.conjugation_tests q b c ρ ht f hf d (fst G (LJ).object)⁻¹
    (snd G (LJ).object ≫ (LJ).inclusion)
  have h3 := TriangularKernelDepth.conjugateLift_triangle q b c ρ ht f hf d (fst G (LJ).object)⁻¹
    (snd G (LJ).object ≫ (LJ).inclusion)
  calc rightConjugation q b c ρ ht f hf d cs ≫ (((LJ).inclusion ≫
        Unitriangular.Preimage.inclusion (k := k) f d) ≫ GroupSchemeKernel.inclusion (k := k) q)
      = ((lift (fst G (LJ).object)⁻¹ (snd G (LJ).object) ≫
          TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs) ≫ (LJ).inclusion) ≫
          (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q) := by
        simp only [rightConjugation, Category.assoc]
    _ = (lift (fst G (LJ).object)⁻¹ (snd G (LJ).object ≫ (LJ).inclusion) ≫
          TriangularKernelDepth.conjugation q b c ρ ht f hf d) ≫
          (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q) := by
        rw [h1]
    _ = TriangularKernelDepth.conjugateLift q b c ρ ht f hf d (fst G (LJ).object)⁻¹
          (snd G (LJ).object ≫ (LJ).inclusion) ≫
          (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q) := by
        rw [h2]
    _ = (fst G (LJ).object)⁻¹ * ((snd G (LJ).object ≫ (LJ).inclusion) ≫
          (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)) *
          (fst G (LJ).object)⁻¹⁻¹ := h3
    _ = _ := by
        rw [inv_inv, mul_assoc]
        simp only [Category.assoc]

/-- **The inverse-right value law** of the leading coordinate on every scheme test:
`val(lift g x ≫ cG ≫ l) = inverse_II(g) * val(x ≫ l) * matrix_JJ(g)`. -/
theorem rightConjugation_value (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G)
    (x : X ⟶ (LJ).object) :
    TwistedDefect.val (lift g x ≫ rightConjugation q b c ρ ht f hf d cs ≫ coordinate q f d cs ij) =
      (TriangularCharacters.arrays G b c ρ X g).inverse ij.val.1 ij.val.1 *
        TwistedDefect.val (x ≫ coordinate q f d cs ij) *
        (TriangularCharacters.arrays G b c ρ X g).matrix ij.val.2 ij.val.2 := by
  have h := TriangularLeadingAction.coordinate_conjugation q b c ρ ht f hf d cs ij.val.1 ij.val.2
    ij.property X g⁻¹ x
  have hA : TriangularCharacters.arrays G b c ρ X g⁻¹ =
      (TriangularCharacters.arrays G b c ρ X g)⁻¹ := map_inv _ g
  rw [hA] at h
  have hl : lift g x ≫ rightConjugation q b c ρ ht f hf d cs =
      lift g⁻¹ x ≫ TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs := by
    rw [rightConjugation, ← Category.assoc, comp_lift, GrpObj.comp_inv, lift_fst, lift_snd]
  rw [← Category.assoc (lift g x) (rightConjugation q b c ρ ht f hf d cs), hl]
  exact h

include hf in
/-- **The stage package** for ANY Stage record equal to `stage f d cs`: the coordinate with its
group law, the transport point to the literal stage, the point comparison, cut vanishing, and the
inverse-right conjugation with its word and universal value law with weight `ratio = χ_J / χ_I`.
The composite `(LJ).inclusion ≫ Preimage.inclusion f d` is literal inclusion of `stage f d cs`. -/
theorem stage_layer (S1 : WholeCharacterIntersection.Stage (GroupSchemeKernel.object (k := k) q))
    (hS1 : S1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
    letI := S1.group
    ∃ l : S1.object ⟶ AdditiveGroupScheme.object k,
      IsMonHom l ∧
      (∃ y0 : S1.object ⟶ (LJ).object,
        S1.inclusion = y0 ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d)) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ S1.object) (y : X ⟶ (LJ).object),
        x ≫ S1.inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          x ≫ l = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) ∧
      (∀ (S0 : WholeCharacterIntersection.Stage (GroupSchemeKernel.object (k := k) q)),
        S0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs) →
        ∀ s : S0.object ⟶ S1.object, s ≫ S1.inclusion = S0.inclusion → s ≫ l = 1) ∧
      ∃ cG : G ⊗ S1.object ⟶ S1.object,
        cG ≫ (S1.inclusion ≫ GroupSchemeKernel.inclusion (k := k) q) =
          (fst G S1.object)⁻¹ * ((snd G S1.object ≫ (S1.inclusion ≫
            GroupSchemeKernel.inclusion (k := k) q)) * fst G S1.object) ∧
        TwistedDefect.val (cG ≫ l) =
          TwistedDefect.val (fst G S1.object ≫ ratio b c ρ ht ij.val.1 ij.val.2) *
            TwistedDefect.val (snd G S1.object ≫ l) := by
  subst hS1
  -- Every component is proved on the literal intersection object; the record's object and
  -- inclusion are definitional fields, matched by `exact`/term elaboration only.
  have hv : TwistedDefect.val (rightConjugation q b c ρ ht f hf d cs ≫ coordinate q f d cs ij) =
      TwistedDefect.val (fst G (LJ).object ≫ ratio b c ρ ht ij.val.1 ij.val.2) *
        TwistedDefect.val (snd G (LJ).object ≫ coordinate q f d cs ij) := by
    have h := rightConjugation_value q b c ρ ht f hf d cs ij (G ⊗ (LJ).object) (fst G (LJ).object)
      (snd G (LJ).object)
    rw [lift_fst_snd, Category.id_comp] at h
    rw [h, ratio_tests]
    ring
  exact ⟨coordinate q f d cs ij, coordinate_isMonHom q f d cs ij,
    ⟨𝟙 _, (Category.id_comp _).symm⟩, fun X x y hxy => coordinate_points q f d cs ij X x y hxy,
    fun S0 hS0 s hs => coordinate_cut q f d cs ij S0 hS0 s hs,
    rightConjugation q b c ρ ht f hf d cs, rightConjugation_word q b c ρ ht f hf d cs, hv⟩

end Stage

section Layer

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance layerKernelGroup' : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance layerKernelHom' : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance layerKernelClosed' : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance layerGaGroup' : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance layerUTGroup' : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))
  (r i : ℕ) (hi : i + 1 < (Unitriangular.Preimage.LeadingGlobal.series f r).length)
  (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})
  (ij : {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})

local instance layerDepthGroup' : GrpObj (Unitriangular.Depth.object k N d) :=
  Unitriangular.Depth.groupObject k N d
local instance layerDepthHom' : IsMonHom (Unitriangular.Depth.inclusion k N d) :=
  Unitriangular.Depth.inclusion_isMonHom k N d
local instance layerDepthClosed' : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left :=
  Unitriangular.Depth.inclusion_closed k N d
local instance layerDepthMono' : Mono (Unitriangular.Depth.inclusion k N d) :=
  Over.mono_of_mono_left _
local instance layerPreimageGroup' : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageHom' : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageClosed' :
    IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageMono' : Mono (Unitriangular.Preimage.inclusion (k := k) f d) :=
  Over.mono_of_mono_left _


local notation "J0" => Unitriangular.Preimage.LeadingGlobal.node f r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "J1" => Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)
local notation "j0" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))) ≫
    GroupSchemeKernel.inclusion q
local notation "j1" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)) ≫ GroupSchemeKernel.inclusion q
local notation "hn0" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "hn1" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (i + 1) hi)
local notation "Q0" => RightInvariantAffine.object j0
local notation "Q1" => RightInvariantAffine.object j1
local notation "p0" => RightInvariantAffine.projection j0
local notation "p1" => RightInvariantAffine.projection j1
local notation "step" => Unitriangular.Preimage.LeadingGlobal.arrow f r i hi
local notation "LJ" => Unitriangular.Preimage.LeadingIntersection.stage f d cs

include ht hf in
/-- **Part (B): the layer law.** At a cut step of series, for every hom
`a : Q0 ⟶ Q1` with `p0 ≫ a = p1`, the layer `N = ker a` has a UNIQUE coordinate `jN` such that
`jN` is a group map, (i) the image of a node point has the leading coordinate `ij` of the same
stage point on every test (at the universal point: `t ≫ jN = l`), and (ii) layer covariance's exact inverse-right
law holds on every scheme test with the weight `a ≫ weight`, where `p1 ≫ weight = ratio = χ_J / χ_I`
(`weight_triangle`). The cover law `hG` is proved inside. -/
theorem layer_hconj [IsClosedImmersion f.left]
    (hA : J0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hB : J1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
    letI := (J0).group
    letI := (J1).group
    letI := (J0).isMonHom
    letI := (J1).isMonHom
    letI := (J0).closed
    letI := (J1).closed
    letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
    letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (j0).left := by
      change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsClosedImmersion (j1).left := by
      change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
    letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
    letI := RightInvariantAffine.group j0 hn0
    letI := RightInvariantAffine.group j1 hn1
    letI := RightInvariantAffine.projection_isMonHom j0 hn0
    letI := RightInvariantAffine.projection_isMonHom j1 hn1
    ∀ (a : Q0 ⟶ Q1) (ha : IsMonHom a), p0 ≫ a = p1 →
      letI := ha
      letI := GroupSchemeKernel.groupObject a
      ∃! jN : GroupSchemeKernel.object a ⟶ AdditiveGroupScheme.object k,
        IsMonHom jN ∧
        (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
            (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
          z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
          x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          z ≫ jN = y ≫ ((LJ).inclusion ≫
            Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) ∧
        ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ Q0)
          (x y : Y ⟶ GroupSchemeKernel.object a),
          y ≫ GroupSchemeKernel.inclusion a = e⁻¹ * ((x ≫ GroupSchemeKernel.inclusion a) * e) →
          TwistedDefect.val (y ≫ jN) =
            TwistedDefect.val (e ≫ a ≫ weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) *
              TwistedDefect.val (x ≫ jN) := by
  try dsimp only
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  letI := RightInvariantAffine.projection_isMonHom j0 hn0
  letI := RightInvariantAffine.projection_isMonHom j1 hn1
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  -- The same factor package of series step.
  obtain ⟨_, a', _, he', t, htg, htri, _, htf, hts, _, _, _, _, _, _, _, _, hUP⟩ :=
    TriangularLeadingSeriesFactor.quotient (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
      (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  have haa : a' = a := RightInvariantAffine.precomposition_injective j0 (he'.trans he.symm)
  subst a'
  -- The stage package on the same node `J1`, and its cut vanishing on `J0`.
  letI := htg
  obtain ⟨l, hl, ⟨y0, hy0⟩, hcmp, hcut, cG, hcG, hval⟩ :=
    stage_layer q b c ρ ht f hf d cs ij (J1) hB
  letI := hl
  have hstep : step ≫ l = 1 :=
    hcut (J0) hA step (Unitriangular.Preimage.LeadingGlobal.arrow_triangle f r i hi)
  -- The layer coordinate: the unique descent of `l` along `t`.
  obtain ⟨jN, hjN, hjNu⟩ := hUP (AdditiveGroupScheme.object k) l (by
    rw [RightInvariantAffine.action, MonObj.mul_comp, Category.assoc, hstep, MonObj.comp_one,
      mul_one])
  -- The faithfully flat reflection of conjugation cover data.
  have hk : IsPullback (GroupSchemeKernel.inclusion a) (toUnit _) a η[Q1] :=
    (show pullback.snd a η[Q1] = toUnit (GroupSchemeKernel.object a) from
      Subsingleton.elim _ _) ▸ IsPullback.of_hasPullback a η[Q1]
  letI : IsClosedImmersion (GroupSchemeKernel.inclusion a).left := GroupSchemeKernel.inclusion_closed a
  letI : IsAffine (GroupSchemeKernel.object a).left :=
    isAffine_of_isAffineHom (GroupSchemeKernel.inclusion a).left
  obtain ⟨hpf, hps⟩ := ClosedFieldInvariantQuotient.flat_surjective j0 hn0
  have hG : TwistedDefect.val (cG ≫ t ≫ jN) =
      TwistedDefect.val (fst G (J1).object ≫ p0 ≫ a ≫
        weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) *
        TwistedDefect.val (snd G (J1).object ≫ t ≫ jN) := by
    rw [hjN, ← Category.assoc p0 a, he, weight_triangle]
    exact hval
  -- (i) The comparison with the leading coordinate, on every test.
  have hcmpN : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
      (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
      z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
      x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
      z ≫ jN = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2) := by
    intro X x z y hz hxy
    have := LayerConjugation.kernel_mono a (GroupSchemeKernel.inclusion a) hk
    have hzt : z = x ≫ t := by
      apply (cancel_mono (GroupSchemeKernel.inclusion a)).mp
      rw [hz, Category.assoc x t, htri]
    rw [hzt, Category.assoc, hjN, hcmp X x y hxy]
  -- `jN` is a group map: reflect its multiplication law along the flat surjective `t ⊗ t`.
  have hhom : IsMonHom jN := by
    apply IntegralCyclicScheme.isMonHom_of_multiplication
    obtain ⟨hf2, hs2⟩ := AffineFaithfulFlatReflection.tensor_cover t t htf hts htf hts
    letI : IsAffine ((J1).object ⊗ (J1).object).left :=
      AffineKernelCharacterDefectDescent.product_affine _ _
    letI : IsAffine (GroupSchemeKernel.object a ⊗ GroupSchemeKernel.object a).left :=
      AffineKernelCharacterDefectDescent.product_affine _ _
    letI : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
    apply AffineFaithfulFlatReflection.hom_ext (t ⊗ₘ t)
      (AffineFaithfulFlatReflection.cover_coordinates (t ⊗ₘ t) hf2 hs2)
    calc (t ⊗ₘ t) ≫ μ[GroupSchemeKernel.object a] ≫ jN
        = ((t ⊗ₘ t) ≫ μ[GroupSchemeKernel.object a]) ≫ jN := (Category.assoc _ _ _).symm
      _ = (μ[(J1).object] ≫ t) ≫ jN := by rw [IsMonHom.mul_hom]
      _ = μ[(J1).object] ≫ l := by rw [Category.assoc, hjN]
      _ = (l ⊗ₘ l) ≫ μ[AdditiveGroupScheme.object k] := IsMonHom.mul_hom l
      _ = ((t ≫ jN) ⊗ₘ (t ≫ jN)) ≫ μ[AdditiveGroupScheme.object k] := by rw [hjN]
      _ = (t ⊗ₘ t) ≫ (jN ⊗ₘ jN) ≫ μ[AdditiveGroupScheme.object k] := by
        rw [← tensorHom_comp_tensorHom, Category.assoc]
  refine ⟨jN, ⟨hhom, hcmpN, LayerConjugation.hconj_of_cover a (GroupSchemeKernel.inclusion a) hk
    p0 t j1 htri cG hcG jN (weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2)
    hpf hps htf hts hG⟩, ?_⟩
  -- Uniqueness: the comparison at the universal point pins `t ≫ jN' = l`.
  rintro jN' ⟨_, hi', _⟩
  apply hjNu
  have h1 := hi' (J1).object (𝟙 _) t y0 (by rw [Category.id_comp, htri])
    (by rw [Category.id_comp]; exact hy0)
  have h2 := hcmp (J1).object (𝟙 _) y0 (by rw [Category.id_comp]; exact hy0)
  rw [Category.id_comp] at h2
  rw [h1, ← h2]

end Layer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TriangularLayer
