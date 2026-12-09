import LocalDensityMass.Geometry.Kernel.SchemeKernel.HyperbolicReducedKernelMap
import LocalDensityMass.Invariants.HyperbolicResidueLastPlaneSquare
import LocalDensityMass.Invariants.HyperbolicReducedKernelTransport

/-! The last-plane extension on the reduced kernels. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice NaiveOrthogonal AffineEtaleReduction

private theorem lastPlaneLiftTriangle
    {C : Type*} [Category C] {X P F N X' P' F' N' : C}
    (ip : P ⟶ P') (ix : X ⟶ X') (iflat : F ⟶ F') (inested : N ⟶ N')
    (pre : X ⟶ P) (plane : P ⟶ N) (v : N ⟶ F) (s : F' ≅ N')
    (a : X' ⟶ P') (b : P' ⟶ N') (c : X' ⟶ F')
    (hPre : pre ≫ ip = ix ≫ a) (hPlane : plane ≫ inested = ip ≫ b)
    (hTransport : v ≫ iflat = inested ≫ s.inv) (hSquare : c ≫ s.hom = a ≫ b) :
    (pre ≫ plane ≫ v) ≫ iflat = ix ≫ c := by
  calc
    (pre ≫ plane ≫ v) ≫ iflat = ix ≫ (a ≫ b) ≫ s.inv := by
      simp only [Category.assoc, hTransport, reassoc_of% hPlane, reassoc_of% hPre]
    _ = ix ≫ (c ≫ s.hom) ≫ s.inv := by rw [hSquare]
    _ = ix ≫ c := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

universe u

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

local notation "Res(" K ", " i ")" => BasedLattice.componentResidueObject K D i
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Bound(" K ", " i ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ i
local notation "U(" K ", " i ", " h ")" => BasedLattice.residualReducedKernelObject K D i h
local notation "Incl(" K ", " i ", " h ")" => BasedLattice.residualReducedKernelSourceInclusion K D i h

section Successor

variable {r : ℕ} (t : Fin (r + 1) → ℕ)

local notation "Pfx" => multiHyperbolicSum D L (Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last r))
local notation "FlatSum" => multiHyperbolicSum D L t
local notation "Nested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

/-- Appending the last plane and transporting back to the flat family by the
reduced-kernel lift of the inverse integral isometry preserves the inclusion into the
special fibre. -/
theorem hyperbolicLastPlane_reducedKernelLift_triangle (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(FlatSum, f)) (hj : Bound(Nested, j))
    (pre : U(L, i, hi) ⟶ U(Pfx, p, hp))
    (hPre : pre ≫ Incl(Pfx, p, hp) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L (Fin.init t) i p hi) :
    let v : U(Nested, j, hj) ⟶ U(FlatSum, f, hf) :=
      integralIsometry_reducedKernelMap (M := FlatSum) D Nested (eLast).symm j f hj hf
    let plane : U(Pfx, p, hp) ⟶ U(Nested, j, hj) :=
      (Pfx).hyperbolicReducedKernelMap D (t (Fin.last r)) p j hp hj
    (pre ≫ plane ≫ v) ≫ Incl(FlatSum, f, hf) =
      Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i f hi := by
  intro v plane
  let s : Res(FlatSum, f) ≅ Res(Nested, j) :=
    integralIsometry_residueIso (M := Nested) D FlatSum eLast f j hf hj
  let a : Res(L, i) ⟶ Res(Pfx, p) :=
    hyperbolicFamily_residueExtension D L (Fin.init t) i p hi
  let b : Res(Pfx, p) ⟶ Res(Nested, j) :=
    (Pfx).hyperbolicResidueExtension D (t (Fin.last r)) p j hp
  let c : Res(L, i) ⟶ Res(FlatSum, f) := hyperbolicFamily_residueExtension D L t i f hi
  let hPlane := (Pfx).hyperbolicReducedKernelMap_inclusion D (t (Fin.last r)) p j hp hj
  have hTransport : v ≫ Incl(FlatSum, f, hf) = Incl(Nested, j, hj) ≫ s.inv := by
    have h := integralIsometry_reducedKernelMap_inclusion
      (M := FlatSum) D Nested (eLast).symm j f hj hf
    have hinv := integralIsometry_residueIso_inv (M := Nested) D FlatSum eLast f j hf hj
    simp only at h hinv
    rw [hinv]
    exact h
  let hSquare := hyperbolicLastPlane_residueSquare D L t i p f j hi hp hf hj
  with_reducible
    refine @lastPlaneLiftTriangle XBase _ (U(L, i, hi)) (U(Pfx, p, hp))
      (U(FlatSum, f, hf)) (U(Nested, j, hj)) (Res(L, i)) (Res(Pfx, p))
      (Res(FlatSum, f)) (Res(Nested, j)) (Incl(Pfx, p, hp)) (Incl(L, i, hi))
      (Incl(FlatSum, f, hf)) (Incl(Nested, j, hj)) pre plane v s a b c ?_ ?_ ?_ ?_
  · with_reducible exact hPre
  · with_reducible exact hPlane
  · with_reducible exact hTransport
  · with_reducible exact hSquare

end Successor

end LocalDensityMass.Manuscript.Section07
