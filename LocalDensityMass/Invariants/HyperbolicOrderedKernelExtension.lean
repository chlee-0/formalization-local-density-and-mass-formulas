import LocalDensityMass.Invariants.HyperbolicEmptyExtension
import LocalDensityMass.Invariants.HyperbolicLastPlaneReducedKernelLift
import LocalDensityMass.Invariants.HyperbolicReducedKernelIso

/-!
The restriction in Lemma 7.8 is iterated in Lemma 7.9 to give the ordered
extension on reduced kernels. At each successor the inverse last-plane
integral isometry identifies the nested sum with the flat sum.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice NaiveOrthogonal AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 3000000

private theorem liftSquare
    {C : Type*} [Category C] {X Y Z W X' Y' Z' W' : C}
    (ix : X ⟶ X') (iy : Y ⟶ Y') (iz : Z ⟶ Z') (iw : W ⟶ W') [Mono iw]
    (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ Z) (d : Z ⟶ W)
    (a' : X' ⟶ Y') (b' : Y' ⟶ W') (c' : X' ⟶ Z') (d' : Z' ⟶ W')
    (ha : a ≫ iy = ix ≫ a') (hb : b ≫ iw = iy ≫ b')
    (hc : c ≫ iz = ix ≫ c') (hd : d ≫ iw = iz ≫ d')
    (h : a' ≫ b' = c' ≫ d') : a ≫ b = c ≫ d := by
  apply (cancel_mono iw).mp
  calc
    (a ≫ b) ≫ iw = ix ≫ (a' ≫ b') := by
      simp only [Category.assoc, hb, reassoc_of% ha]
    _ = ix ≫ (c' ≫ d') := congrArg (ix ≫ ·) h
    _ = (c ≫ d) ≫ iw := by
      simp only [Category.assoc, hd, reassoc_of% hc]

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

attribute [local irreducible] BasedLattice.residualReducedKernelObject
  BasedLattice.residualReducedKernelSourceInclusion
  BasedLattice.componentResidueProjection
  BasedLattice.geometricDilatationStage_identityDefect BasedLattice.multiHyperbolicSum

local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Res(" K ", " i ")" =>
  (@BasedLattice.componentResidueObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "U(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelObject A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Incl(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelSourceInclusion A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "UG(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelGroup A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Family(" t ")" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n _ D L t)
local notation "Hom(" X ", " Y ")" => (@Quiver.Hom XBase _ X Y)
local notation "Iso(" X ", " Y ")" => (@CategoryTheory.Iso XBase _ X Y)

section Isometry

variable {m : ℕ} {M : BasedLattice A F m} (e : L.IntegralIsometry M)

private theorem reducedKernelIso_hom_inclusion (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(M, j)) :
    let X : XBase := U(L, i, hi)
    let Y : XBase := U(M, j, hj)
    let u : X ≅ Y := @integralIsometry_reducedKernelIso A F κ commRingA domainA dvrA
      completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n m D L M e i j hi hj
    let s : Iso(Res(L, i), Res(M, j)) := integralIsometry_residueIso (M := M) D L e i j hi hj
    u.hom ≫ Incl(M, j, hj) = Incl(L, i, hi) ≫ s.hom := by
  intro X Y u s
  change integralIsometry_reducedKernelMap (M := M) D L e i j hi hj ≫ Incl(M, j, hj) =
    Incl(L, i, hi) ≫ s.hom
  with_reducible exact integralIsometry_reducedKernelMap_inclusion (M := M) D L e i j hi hj

private theorem reducedKernelMap_isMonHom (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(M, j)) :
    let X : XBase := U(L, i, hi)
    let Y : XBase := U(M, j, hj)
    letI : GrpObj X := UG(L, i, hi)
    letI : GrpObj Y := UG(M, j, hj)
    let f : X ⟶ Y := @integralIsometry_reducedKernelMap A F κ commRingA domainA dvrA
      completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n m D L M e i j hi hj
    IsMonHom f := by
  letI := UG(L, i, hi)
  letI := UG(M, j, hj)
  have h := integralIsometry_reducedKernelIso_isMonHom (M := M) D L e i j hi hj
  change IsMonHom (integralIsometry_reducedKernelMap (M := M) D L e i j hi hj) at h
  with_reducible exact h

end Isometry

private structure FamilyLift {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) where
  hom : Hom(U(L, i, hi), U(Family(t), j, hj))
  inclusion : hom ≫ Incl(Family(t), j, hj) =
    Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i j hi
  isMonHom :
    letI := UG(L, i, hi)
    letI := UG(Family(t), j, hj)
    IsMonHom hom

private theorem emptyKernelLift_inclusion (t : Fin 0 → ℕ) (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) :
    let e : L.IntegralIsometry (Family(t)) :=
      QuadraticMap.IsometryEquiv.symm (hyperbolicEmptyIsometry D L t)
    let u : Iso(U(L, i, hi), U(Family(t), j, hj)) :=
      integralIsometry_reducedKernelIso (M := Family(t)) D L e i j hi hj
    u.hom ≫ Incl(Family(t), j, hj) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i j hi := by
  intro e u
  let s : Iso(Res(L, i), Res(Family(t), j)) :=
    integralIsometry_residueIso (M := Family(t)) D L e i j hi hj
  let hResidue := hyperbolicEmpty_residueExtension D L t i j hi hj
  have hu : u.hom ≫ Incl(Family(t), j, hj) = Incl(L, i, hi) ≫ s.hom := by
    with_reducible exact reducedKernelIso_hom_inclusion (M := Family(t)) D L e i j hi hj
  have hs : hyperbolicFamily_residueExtension D L t i j hi = s.hom := by
    with_reducible exact hResidue
  exact hu.trans (congrArg
    (fun a : Hom(Res(L, i), Res(Family(t), j)) => Incl(L, i, hi) ≫ a) hs.symm)

private def emptyKernelLift (t : Fin 0 → ℕ) (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) : FamilyLift D L t i j hi hj := by
  let e : L.IntegralIsometry (Family(t)) :=
    QuadraticMap.IsometryEquiv.symm (hyperbolicEmptyIsometry D L t)
  let u : Iso(U(L, i, hi), U(Family(t), j, hj)) :=
    integralIsometry_reducedKernelIso (M := Family(t)) D L e i j hi hj
  let hTriangle := emptyKernelLift_inclusion D L t i j hi hj
  let hMon := integralIsometry_reducedKernelIso_isMonHom (M := Family(t)) D L e i j hi hj
  with_reducible refine ⟨u.hom, ?_, ?_⟩
  · with_reducible exact hTriangle
  · with_reducible exact hMon

section Successor

variable {r : ℕ} (t : Fin (r + 1) → ℕ)

local notation "Pfx" => Family(Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last r))
local notation "FlatSum" => Family(t)
local notation "Nested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

private theorem lastPlaneKernelLift_isMonHom (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j))
    (pre : FamilyLift D L (Fin.init t) i p hi hp) :
    let a : Hom(U(L, i, hi), U(Pfx, p, hp)) := pre.hom
    let b : Hom(U(Pfx, p, hp), U(Nested, j, hj)) :=
      (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
    let v : Hom(U(Nested, j, hj), U(FlatSum, f, hf)) :=
      integralIsometry_reducedKernelMap (M := FlatSum) D Nested (eLast).symm j f hj hf
    letI := UG(L, i, hi)
    letI := UG(FlatSum, f, hf)
    IsMonHom (a ≫ b ≫ v) := by
  intro a b v
  letI := UG(L, i, hi)
  letI := UG(Pfx, p, hp)
  letI := UG(Nested, j, hj)
  letI := UG(FlatSum, f, hf)
  letI : IsMonHom a := by with_reducible exact pre.isMonHom
  letI : IsMonHom b := by
    with_reducible exact (Pfx).hyperbolicReducedKernelMap_isMonHom D (t (Fin.last r)) p j hp hj
  letI : IsMonHom v := by
    with_reducible exact reducedKernelMap_isMonHom (M := FlatSum) D Nested (eLast).symm j f hj hf
  letI : IsMonHom (b ≫ v) := CategoryTheory.instIsMonHomComp b v
  change IsMonHom (a ≫ b ≫ v)
  exact CategoryTheory.instIsMonHomComp a (b ≫ v)

private theorem lastPlaneKernelLift_inclusion (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j))
    (pre : FamilyLift D L (Fin.init t) i p hi hp) :
    let a : Hom(U(L, i, hi), U(Pfx, p, hp)) := pre.hom
    let b : Hom(U(Pfx, p, hp), U(Nested, j, hj)) :=
      (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
    let v : Hom(U(Nested, j, hj), U(FlatSum, f, hf)) :=
      integralIsometry_reducedKernelMap (M := FlatSum) D Nested (eLast).symm j f hj hf
    (a ≫ b ≫ v) ≫ Incl(FlatSum, f, hf) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i f hi := by
  intro a b v
  have ha : a ≫ Incl(Pfx, p, hp) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L (Fin.init t) i p hi := by
    with_reducible exact pre.inclusion
  let hTriangle :=
    hyperbolicLastPlane_reducedKernelLift_triangle D L t i p f j hi hp hf hj a ha
  with_reducible exact hTriangle

set_option maxHeartbeats 5000000 in
private theorem lastPlaneKernelLift_exists (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j))
    (pre : FamilyLift D L (Fin.init t) i p hi hp) : Nonempty (FamilyLift D L t i f hi hf) := by
  let a : Hom(U(L, i, hi), U(Pfx, p, hp)) := pre.hom
  let b : Hom(U(Pfx, p, hp), U(Nested, j, hj)) :=
    (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
  let v : Hom(U(Nested, j, hj), U(FlatSum, f, hf)) :=
    integralIsometry_reducedKernelMap (M := FlatSum) D Nested (eLast).symm j f hj hf
  let hTriangle := lastPlaneKernelLift_inclusion D L t i p f j hi hp hf hj pre
  let hMon := lastPlaneKernelLift_isMonHom D L t i p f j hi hp hf hj pre
  with_reducible refine ⟨⟨a ≫ b ≫ v, ?_, ?_⟩⟩
  · with_reducible exact hTriangle
  · with_reducible exact hMon

end Successor

private theorem orderedKernelLift_exists (i : ℕ) (hi : Bound(L, i)) :
    ∀ (k : ℕ) (t : Fin k → ℕ) (j : ℕ) (hj : Bound(Family(t), j)),
      Nonempty (FamilyLift D L t i j hi hj) :=
  Nat.rec
    (motive := fun k =>
      ∀ (t : Fin k → ℕ) (j : ℕ) (hj : Bound(Family(t), j)), Nonempty (FamilyLift D L t i j hi hj))
    (fun t j hj => ⟨emptyKernelLift D L t i j hi hj⟩)
    (fun r ih t f hf => by
      let P := Family(Fin.init t)
      let N := multiHyperbolicSum D P (fun _ : Fin 1 => t (Fin.last r))
      let p := P.geometricDilatationStage_identityDefect D 0
      let j := N.geometricDilatationStage_identityDefect D 0
      let hp : Bound(P, p) := le_rfl
      let hj : Bound(N, j) := le_rfl
      obtain ⟨pre⟩ := ih (Fin.init t) p hp
      with_reducible exact lastPlaneKernelLift_exists D L t i p f j hi hp hf hj pre)

-- The closed target kernel inclusion makes the resulting lift unique. The
-- empty and last-plane equations below identify this choice with the stated
-- transports for all admissible stages.
private def orderedKernelLift (i : ℕ) (hi : Bound(L, i))
    (k : ℕ) (t : Fin k → ℕ) (j : ℕ) (hj : Bound(Family(t), j)) :
    FamilyLift D L t i j hi hj :=
  Classical.choice (orderedKernelLift_exists D L i hi k t j hj)

section Family

variable {k : ℕ} (t : Fin k → ℕ)

/-- Successive plane extensions give a map between the reduced kernels. -/
def hyperbolicFamily_reducedKernelExtension (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) :
    Hom(U(L, i, hi), U(Family(t), j, hj)) :=
  (orderedKernelLift D L i hi k t j hj).hom

/-- The successive extension lies over the whole-family residue arrow. -/
theorem hyperbolicFamily_reducedKernelExtension_inclusion (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) :
    let f : Hom(U(L, i, hi), U(Family(t), j, hj)) :=
      hyperbolicFamily_reducedKernelExtension D L t i j hi hj
    f ≫ Incl(Family(t), j, hj) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i j hi := by
  exact (orderedKernelLift D L i hi k t j hj).inclusion

/-- The successive extension is a homomorphism of the group objects. -/
theorem hyperbolicFamily_reducedKernelExtension_isMonHom (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) :
    letI := UG(L, i, hi)
    letI := UG(Family(t), j, hj)
    let f : Hom(U(L, i, hi), U(Family(t), j, hj)) :=
      hyperbolicFamily_reducedKernelExtension D L t i j hi hj
    IsMonHom f := by
  exact (orderedKernelLift D L i hi k t j hj).isMonHom

end Family

/-- At the empty family the map is the transport along the empty-sum identification. -/
theorem hyperbolicEmpty_reducedKernelExtension (t : Fin 0 → ℕ) (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(Family(t), j)) :
    let u : Iso(U(L, i, hi), U(Family(t), j, hj)) := integralIsometry_reducedKernelIso (M := Family(t)) D L
      (QuadraticMap.IsometryEquiv.symm (hyperbolicEmptyIsometry D L t)) i j hi hj
    hyperbolicFamily_reducedKernelExtension D L t i j hi hj = u.hom := by
  intro u
  letI := (Family(t)).residualReducedKernelSourceInclusion_closed D j hj
  letI : Mono (Incl(Family(t), j, hj)) := Over.mono_of_mono_left _
  let hFamily := hyperbolicFamily_reducedKernelExtension_inclusion D L t i j hi hj
  let hEmpty := emptyKernelLift_inclusion D L t i j hi hj
  apply (cancel_mono (Incl(Family(t), j, hj))).mp
  with_reducible exact hFamily.trans hEmpty.symm

section LastPlane

variable {r : ℕ} (t : Fin (r + 1) → ℕ)

local notation "Pfx" => Family(Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last r))
local notation "FlatSum" => Family(t)
local notation "Nested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

/-- The last-plane formula holds at any independently terminal prefix and nested stages. -/
theorem hyperbolicLastPlane_reducedKernelExtension (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j)) :
    let flat : Hom(U(L, i, hi), U(FlatSum, f, hf)) :=
      hyperbolicFamily_reducedKernelExtension D L t i f hi hf
    let pre : Hom(U(L, i, hi), U(Pfx, p, hp)) :=
      hyperbolicFamily_reducedKernelExtension D L (Fin.init t) i p hi hp
    let plane : Hom(U(Pfx, p, hp), U(Nested, j, hj)) :=
      (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
    let v : Hom(U(Nested, j, hj), U(FlatSum, f, hf)) :=
      integralIsometry_reducedKernelMap (M := FlatSum) D Nested (eLast).symm j f hj hf
    flat = pre ≫ plane ≫ v := by
  intro flat pre plane v
  letI := (FlatSum).residualReducedKernelSourceInclusion_closed D f hf
  letI : Mono (Incl(FlatSum, f, hf)) := Over.mono_of_mono_left _
  have hPre := hyperbolicFamily_reducedKernelExtension_inclusion D L (Fin.init t) i p hi hp
  have hFlat := hyperbolicFamily_reducedKernelExtension_inclusion D L t i f hi hf
  have hStep := hyperbolicLastPlane_reducedKernelLift_triangle D L t i p f j hi hp hf hj pre hPre
  apply (cancel_mono (Incl(FlatSum, f, hf))).mp
  with_reducible exact hFlat.trans hStep.symm

/-- The forward form of the last-plane equation is the restriction of the residue square. -/
theorem hyperbolicLastPlane_reducedKernelSquare (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j)) :
    let flat : Hom(U(L, i, hi), U(FlatSum, f, hf)) :=
      hyperbolicFamily_reducedKernelExtension D L t i f hi hf
    let u : Iso(U(FlatSum, f, hf), U(Nested, j, hj)) :=
      integralIsometry_reducedKernelIso (M := Nested) D FlatSum eLast f j hf hj
    let pre : Hom(U(L, i, hi), U(Pfx, p, hp)) :=
      hyperbolicFamily_reducedKernelExtension D L (Fin.init t) i p hi hp
    let plane : Hom(U(Pfx, p, hp), U(Nested, j, hj)) :=
      (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
    flat ≫ u.hom = pre ≫ plane := by
  intro flat u pre plane
  let a : Hom(Res(L, i), Res(FlatSum, f)) := hyperbolicFamily_residueExtension D L t i f hi
  let s : Iso(Res(FlatSum, f), Res(Nested, j)) :=
    integralIsometry_residueIso (M := Nested) D FlatSum eLast f j hf hj
  let c : Hom(Res(L, i), Res(Pfx, p)) :=
    hyperbolicFamily_residueExtension D L (Fin.init t) i p hi
  let d : Hom(Res(Pfx, p), Res(Nested, j)) :=
    (Pfx).hyperbolicResidueExtension D (t (Fin.last r)) p j hp
  letI := (Nested).residualReducedKernelSourceInclusion_closed D j hj
  letI hMono : Mono (Incl(Nested, j, hj)) := Over.mono_of_mono_left _
  let hFlat := hyperbolicFamily_reducedKernelExtension_inclusion D L t i f hi hf
  let hTransport := reducedKernelIso_hom_inclusion (M := Nested) D FlatSum eLast f j hf hj
  let hPre := hyperbolicFamily_reducedKernelExtension_inclusion D L (Fin.init t) i p hi hp
  let hPlane := (Pfx).hyperbolicReducedKernelMap_inclusion D (t (Fin.last r)) p j hp hj
  let hSquare := hyperbolicLastPlane_residueSquare D L t i p f j hi hp hf hj
  with_reducible
    refine @liftSquare XBase _ (U(L, i, hi)) (U(FlatSum, f, hf)) (U(Pfx, p, hp)) (U(Nested, j, hj))
      (Res(L, i)) (Res(FlatSum, f)) (Res(Pfx, p)) (Res(Nested, j))
      (Incl(L, i, hi)) (Incl(FlatSum, f, hf)) (Incl(Pfx, p, hp)) (Incl(Nested, j, hj)) hMono
      flat u.hom pre plane a s.hom c d ?_ ?_ ?_ ?_ ?_
  · with_reducible exact hFlat
  · with_reducible exact hTransport
  · with_reducible exact hPre
  · with_reducible exact hPlane
  · with_reducible exact hSquare

end LastPlane

end LocalDensityMass.Manuscript.Section07
