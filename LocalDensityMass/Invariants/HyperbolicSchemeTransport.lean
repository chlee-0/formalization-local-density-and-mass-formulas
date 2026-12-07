import LocalDensityMass.Invariants.HyperbolicUniversalSquare

/-! The affine naive extensions and their lifts to smooth stages. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice NaiveOrthogonal AffineEtaleReduction

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n m : ℕ}
  {L : BasedLattice A F n} {M : BasedLattice A F m}

omit [IsDomain A] [CharZero A] in
private theorem affineMap_id (R : Type u) [CommRing R] [Algebra A R] :
    affineMap (AlgHom.id A R) = 𝟙 (affine (A := A) R) := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

/-- The scheme map induced by the whole naive conjugation. -/
def integralIsometry_naiveHom (e : L.IntegralIsometry M) :
    Over.mk (projection L.gram) ⟶ Over.mk (projection M.gram) :=
  affineMap (integralIsometry_naiveCoordinates e)

private theorem integralIsometry_naivePoint_symm
    (e : L.IntegralIsometry M) {T : Type u} [CommRing T] [Algebra A T]
    (p : Point L.gram T) :
    integralIsometry_naivePoint e.symm (integralIsometry_naivePoint e p) = p := by
  let f := e.toLinearEquiv
  let c := f.toLinearMap.toMatrix'.map (algebraMap A T)
  let b := f.symm.toLinearMap.toMatrix'.map (algebraMap A T)
  have right {i j : ℕ} (g : (Fin i → A) ≃ₗ[A] (Fin j → A)) :
      g.toLinearMap.toMatrix'.map (algebraMap A T) *
        g.symm.toLinearMap.toMatrix'.map (algebraMap A T) = 1 := by
    have he : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact g.apply_symm_apply x
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, he, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : b * c = 1 := by simpa only [LinearEquiv.symm_symm] using right f.symm
  have cancel (P : Matrix (Fin n) (Fin n) T) : b * (c * P * b) * c = P := by
    calc
      _ = (b * c) * P * (b * c) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hb, Matrix.one_mul, Matrix.mul_one]
  apply Point.ext
  · exact cancel p.matrix
  · exact cancel p.inverse

/-- Naive inverse maps cancel on the whole coordinate ring. -/
theorem integralIsometry_naiveHom_comp_symm (e : L.IntegralIsometry M) :
    integralIsometry_naiveHom e ≫ integralIsometry_naiveHom e.symm =
      𝟙 (Over.mk (projection L.gram)) := by
  change affineMap (integralIsometry_naiveCoordinates e) ≫
    affineMap (integralIsometry_naiveCoordinates e.symm) = 𝟙 (affine (A := A) (Ring L.gram))
  rw [← affineMap_comp, ← affineMap_id (A := A) (Ring L.gram)]
  congr 1
  apply (represented L.gram).injective
  rw [integralIsometry_naiveCoordinates_represented, ← AlgHom.id_comp
    (integralIsometry_naiveCoordinates e), integralIsometry_naiveCoordinates_represented]
  exact integralIsometry_naivePoint_symm e _

variable {κ : Type u} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
  (D : DyadicBase A κ)

private theorem hyperbolicNaivePoint_map (L : BasedLattice A F n)
    {k : ℕ} (t : Fin k → ℕ)
    {T U : Type u} [CommRing T] [CommRing U] [Algebra A T] [Algebra A U]
    (φ : T →ₐ[A] U) (p : Point L.gram T) :
    (L.hyperbolicNaivePoint D t p).map (multiHyperbolicSum D L t).gram φ =
      L.hyperbolicNaivePoint D t (p.map L.gram φ) := by
  apply Point.ext <;>
    simp only [Point.map, hyperbolicNaivePoint_matrix, hyperbolicNaivePoint_inverse,
      hyperbolicMatrixExtension, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_one,
      map_zero, map_one]

private theorem hyperbolicNaiveExtension_affine (L : BasedLattice A F n)
    {k : ℕ} (t : Fin k → ℕ) :
    L.hyperbolicNaiveExtension D t = affineMap
      (lift (multiHyperbolicSum D L t).gram (L.hyperbolicNaivePoint D t
        (represented L.gram (AlgHom.id A (Ring L.gram))))) := by
  let H := (multiHyperbolicSum D L t).gram
  let N := affineTest (A := A) (Ring L.gram)
  let g := overHomEquiv L.gram N (𝟙 N)
  let sections := (affineGlobalEquiv (A := A) (Ring L.gram)).toAlgHom
  have hid : affinePoint L.gram (AlgHom.id A (Ring L.gram)) = 𝟙 N :=
    affineMap_id (A := A) _
  have hsections : sections.comp g = AlgHom.id A (Ring L.gram) := by
    simpa only [hid] using affinePoint_coordinates L.gram (AlgHom.id A (Ring L.gram))
  let p := L.hyperbolicNaivePoint D t (represented L.gram (AlgHom.id A (Ring L.gram)))
  have hpoints : (schemeRepresented H).homEquiv (L.hyperbolicNaiveExtension D t) =
      L.hyperbolicNaivePoint D t (represented L.gram g) :=
    (schemeRepresented H).homEquiv.apply_symm_apply _
  apply (schemeRepresented H).homEquiv.injective
  apply (Point.mapEquiv H (affineGlobalEquiv (A := A) (Ring L.gram))).injective
  change ((schemeRepresented H).homEquiv (L.hyperbolicNaiveExtension D t)).map H sections =
    (represented H (overHomEquiv H N (affinePoint H (lift H p)))).map H sections
  rw [hpoints, ← represented_natural H sections, affinePoint_coordinates, represented_lift]
  have hsource : (represented L.gram g).map L.gram sections =
      represented L.gram (AlgHom.id A (Ring L.gram)) := by
    rw [← represented_natural, hsections]
  exact (hyperbolicNaivePoint_map D L t sections (represented L.gram g)).trans
    (congrArg (L.hyperbolicNaivePoint D t) hsource)

variable (L : BasedLattice A F n) {k : ℕ} (t : Fin (k + 1) → ℕ)

local notation "Pfx" => multiHyperbolicSum D L (Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last k))
local notation "LFlat" => multiHyperbolicSum D L t
local notation "LNested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

set_option maxHeartbeats 600000 in
/-- The square compares the two existing scheme extension arrows. -/
theorem hyperbolicLastPlane_naiveSchemeSquare :
    L.hyperbolicNaiveExtension D t ≫ integralIsometry_naiveHom (eLast) =
      L.hyperbolicNaiveExtension D (Fin.init t) ≫ (Pfx).hyperbolicNaiveExtension D last := by
  let p := represented L.gram (AlgHom.id A (Ring L.gram))
  let q := represented (Pfx).gram (AlgHom.id A (Ring (Pfx).gram))
  let a := lift (LFlat).gram (L.hyperbolicNaivePoint D t p)
  let b := lift (Pfx).gram (L.hyperbolicNaivePoint D (Fin.init t) p)
  let c := lift (LNested).gram ((Pfx).hyperbolicNaivePoint D last q)
  have hc : b.comp c = lift (LNested).gram
      ((Pfx).hyperbolicNaivePoint D last (L.hyperbolicNaivePoint D (Fin.init t) p)) := by
    change b.comp (lift (LNested).gram ((Pfx).hyperbolicNaivePoint D last q)) = _
    rw [lift_natural, hyperbolicNaivePoint_map]
    have hq : q.map (Pfx).gram b = L.hyperbolicNaivePoint D (Fin.init t) p := by
      change (represented (Pfx).gram (AlgHom.id A (Ring (Pfx).gram))).map (Pfx).gram b = _
      rw [← represented_natural, AlgHom.comp_id]
      exact represented_lift _ _
    rw [hq]
  have h : a.comp (integralIsometry_naiveCoordinates (eLast)) = b.comp c :=
    (hyperbolicLastPlane_universalSquare D L t).trans hc.symm
  have ha : (L.hyperbolicNaiveExtension D t).left = Spec.map (CommRingCat.ofHom a.toRingHom) :=
    congrArg Over.Hom.left (hyperbolicNaiveExtension_affine D L t)
  have hb : (L.hyperbolicNaiveExtension D (Fin.init t)).left =
      Spec.map (CommRingCat.ofHom b.toRingHom) :=
    congrArg Over.Hom.left (hyperbolicNaiveExtension_affine D L (Fin.init t))
  have hlast : ((Pfx).hyperbolicNaiveExtension D last).left =
      Spec.map (CommRingCat.ofHom c.toRingHom) :=
    congrArg Over.Hom.left (hyperbolicNaiveExtension_affine D Pfx last)
  apply Over.OverMorphism.ext
  change (L.hyperbolicNaiveExtension D t).left ≫
      Spec.map (CommRingCat.ofHom (integralIsometry_naiveCoordinates (eLast)).toRingHom) =
        (L.hyperbolicNaiveExtension D (Fin.init t)).left ≫
          ((Pfx).hyperbolicNaiveExtension D last).left
  rw [ha, hb, hlast]
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (integralIsometry_naiveCoordinates (eLast)).toRingHom) =
        Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom c.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (a.comp (integralIsometry_naiveCoordinates (eLast))).toRingHom) =
    Spec.map (CommRingCat.ofHom (b.comp c).toRingHom)
  exact congrArg
    (fun z : Ring (LNested).gram →ₐ[A] Ring L.gram => Spec.map (CommRingCat.ofHom z.toRingHom)) h

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

local notation "Stage(" K ", " j ")" => affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Compare(" K ", " j ")" => BasedLattice.geometricDilatationSourceComparisonOver K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j

/-- Lift conjugation from a terminal smooth source to any target stage. -/
def integralIsometry_stageHom (e : L.IntegralIsometry M) (i j : ℕ) (hi : Bound(L, i)) :
    Stage(L, i) ⟶ Stage(M, j) := by
  letI : Smooth (Stage(L, i)).hom := (L.geometricDilatationStage_terminalSmooth D i hi).2.2
  exact (M.geometricDilatationSource_smoothSchemeHomEquiv D j (Stage(L, i))).symm
    (Compare(L, i) ≫ integralIsometry_naiveHom e)

/-- Postcomposition recovers the full naive conjugation. -/
theorem integralIsometry_stageHom_comparison (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) :
    integralIsometry_stageHom D L e i j hi ≫ Compare(M, j) =
      Compare(L, i) ≫ integralIsometry_naiveHom e := by
  let : Smooth (Stage(L, i)).hom := (L.geometricDilatationStage_terminalSmooth D i hi).2.2
  exact (M.geometricDilatationSource_smoothSchemeHomEquiv D j (Stage(L, i))).apply_symm_apply _

private theorem integralIsometry_stageHom_comp_symm (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j)) :
    integralIsometry_stageHom D L e i j hi ≫ integralIsometry_stageHom D M e.symm j i hj =
      𝟙 (Stage(L, i)) := by
  let : Smooth (Stage(L, i)).hom := (L.geometricDilatationStage_terminalSmooth D i hi).2.2
  apply (L.geometricDilatationSource_smoothSchemeHomEquiv D i (Stage(L, i))).injective
  rw [geometricDilatationSource_smoothSchemeHomEquiv_apply,
    geometricDilatationSource_smoothSchemeHomEquiv_apply, Category.assoc,
    integralIsometry_stageHom_comparison, ← Category.assoc,
    integralIsometry_stageHom_comparison]
  simp only [Category.assoc, integralIsometry_naiveHom_comp_symm, Category.comp_id, Category.id_comp]

/-- Independently chosen terminal stages are isomorphic over the base. -/
def integralIsometry_stageIso (e : L.IntegralIsometry M) (i j : ℕ)
    (hi : Bound(L, i)) (hj : Bound(M, j)) : Stage(L, i) ≅ Stage(M, j) where
  hom := integralIsometry_stageHom D L e i j hi
  inv := integralIsometry_stageHom D M e.symm j i hj
  hom_inv_id := integralIsometry_stageHom_comp_symm D L e i j hi hj
  inv_hom_id := by
    have h : e.symm.symm = e := DFunLike.ext _ _ (fun _ => rfl)
    simpa only [h] using
      integralIsometry_stageHom_comp_symm D M e.symm j i hj hi

set_option maxHeartbeats 600000 in
/-- The smooth-stage extensions form the flat versus nested square. -/
theorem hyperbolicLastPlane_stageSquare (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(LFlat, f)) :
    L.hyperbolicModelExtension D t i f hi ≫
        integralIsometry_stageHom D LFlat (eLast) f j hf =
      L.hyperbolicModelExtension D (Fin.init t) i p hi ≫
        (Pfx).hyperbolicModelExtension D last p j hp := by
  let : Smooth (Stage(L, i)).hom := (L.geometricDilatationStage_terminalSmooth D i hi).2.2
  apply ((LNested).geometricDilatationSource_smoothSchemeHomEquiv D j (Stage(L, i))).injective
  have flat := congrArg
    (fun h : Stage(L, i) ⟶ Over.mk (projection (LFlat).gram) =>
      h ≫ integralIsometry_naiveHom (eLast))
    (L.hyperbolicModelExtension_comparison D t i f hi)
  have extendedPrefix := congrArg
    (fun h : Stage(L, i) ⟶ Over.mk (projection (Pfx).gram) =>
      h ≫ (Pfx).hyperbolicNaiveExtension D last)
    (L.hyperbolicModelExtension_comparison D (Fin.init t) i p hi)
  simp only [Category.assoc] at flat extendedPrefix
  simp only [geometricDilatationSource_smoothSchemeHomEquiv_apply, Category.assoc,
    integralIsometry_stageHom_comparison, hyperbolicModelExtension_comparison,
    flat, extendedPrefix, hyperbolicLastPlane_naiveSchemeSquare]

end LocalDensityMass.Manuscript.Section07
