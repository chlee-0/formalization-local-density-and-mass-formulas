import Mathlib.AlgebraicGeometry.Modules.Tilde
/-! Affine pullback of associated module sheaves from the tilde,
scalar-extension and sheaf-pullback adjunctions. The right-adjoint comparison
retains the global sections and their coordinate-ring scalar actions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass
variable {R S : CommRingCat.{u}} (f : R ⟶ S)
/-- Global sections of affine pushforward retain the restricted scalar action. -/
def affinePushforwardGammaIsoApp (N : (Spec S).Modules) :
    (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map f)).obj N) ≅
      (ModuleCat.restrictScalars f.hom).obj ((moduleSpecΓFunctor (R := S)).obj N) := by
  let M := (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map f)).obj N)
  let M' := (ModuleCat.restrictScalars f.hom).obj ((moduleSpecΓFunctor (R := S)).obj N)
  exact LinearEquiv.toModuleIso (X₁ := M) (X₂ := M')
    (m₁ := M.isModule) (m₂ := M'.isModule) {
    __ := AddEquiv.refl _
    map_smul' := fun r x => by
      dsimp [M, M', moduleSpecΓFunctor, modulesSpecToSheaf, ModuleCat.restrictScalars,
        ModuleCat.RestrictScalars.obj', SheafOfModules.forgetToSheafModuleCat,
        PresheafOfModules.forgetToPresheafModuleCat,
        PresheafOfModules.forgetToPresheafModuleCatObj,
        PresheafOfModules.forgetToPresheafModuleCatObjObj]
      change (show Γ(Spec S, ⊤) from
          (Spec.map f).appTop ((StructureSheaf.globalSectionsIso R).hom r)) •
          (show Γ(N, ⊤) from x) =
        (show Γ(Spec S, ⊤) from (StructureSheaf.globalSectionsIso S).hom (f r)) •
          (show Γ(N, ⊤) from x)
      have h : (Spec.map f).appTop ((StructureSheaf.globalSectionsIso R).hom r) =
          ((StructureSheaf.globalSectionsIso S).hom (f r)) := by
        exact (congrArg (fun h : R ⟶ Γ(Spec S, ⊤) => h r)
          (Scheme.ΓSpecIso_inv_naturality f)).symm
      rw [h]
  }

/-- The global-section comparison is natural for every module sheaf. -/
def affinePushforwardGammaIso :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom :=
  NatIso.ofComponents (affinePushforwardGammaIsoApp f) (by intro N N' g; ext x; rfl)

/-- Adjoint uniqueness identifies affine tilde pullback with scalar extension. -/
def affineTildePullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  (((tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
      (affinePushforwardGammaIso f)).leftAdjointUniq
        ((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := S)))
/-- The affine pullback isomorphism on every module. -/
def affineTildePullbackObjIso (M : ModuleCat R) :
    (Scheme.Modules.pullback (Spec.map f)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars f.hom).obj M) :=
  (affineTildePullbackIso f).app M
end LocalDensityMass
