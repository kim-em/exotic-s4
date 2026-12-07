module

public import ExoticS4.Lib.Homological.DGCat.WidthQuotientDiagonal
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration

/-!
# Drinfeld's module criterion for the old-object bar

At X 2224–2228 the smaller stage is full. The right slices of its diagonal
cofiber detect the image of derived induction. In the unnormalized bar model
the map from an original Hom to quotient words is inclusion into the
composition cone (RT-F11, round three). Its cone passes this test.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

open Strict Bimodule GComplex

variable {k : Type} [Field k] {C D Q : DGCat k} (J : DGFunctor C D)

local notation "Δ" => diagonal D
local notation "ε" => J.widthCounit Δ
local notation "W" => J.widthCofiber Δ

private theorem acyclic_iff_of_qi {A B : GComplex k} (f : GComplex.Hom A B) (hf : f.QuasiIso) :
    A.Acyclic ↔ B.Acyclic :=
  ⟨fun h y => let ⟨x, hx⟩ := hf.2 y
              hx ▸ (h x ▸ map_zero f.mapH),
   fun h _ => hf.1 ((h _).trans (map_zero f.mapH).symm)⟩

/-- A module belongs to the image of derived induction exactly when every
right module vanishing on the old objects has zero derived tensor with it
(Drinfeld, Proposition 1.4, X 2224–2228). The converse uses the individual
right slices of the actual width diagonal as test modules. -/
theorem induced_iff_bar_orthogonal (hJ : J.IsQuasiFullyFaithful) (L : D.LeftModule) :
    (∀ b, (J.relativeAugApp L b).QuasiIso) ↔
      ∀ M : D.RightModule, (∀ c, (M.obj (J.obj c)).Acyclic) → (barTensor M L).Acyclic :=
  ⟨fun h M hm => J.bar_acyclic_of_induced M L hm h,
   fun h b => (J.relativeAugApp L b).quasiIso_of_acyclic_cone
     ((acyclic_iff_of_qi _ (J.widthDiagonalCapComparison_quasiIso L b)).mp
       (h ((W).right b) (fun c => J.widthDiagonal_acyclic_from_image hJ c b)))⟩

/-- Derived induction of any old coefficient satisfies the counit criterion
on the whole larger stage, including new generators (X 2226–2228). -/
theorem induced_counit (hJ : J.IsQuasiFullyFaithful) (X : C.LeftModule) :
    ∀ b, (J.relativeAugApp (J.induceLeft X) b).QuasiIso :=
  (J.induced_iff_bar_orthogonal hJ _).2 fun M hm =>
    (acyclic_iff_of_qi _ (J.derivedChangeOfRings_quasiIso M X)).mpr
      (barTensor_acyclic_right _ _ hm)

/-- Old representables are generators satisfying the counit test (X 2224–2228). -/
theorem induced_yoneda (hJ : J.IsQuasiFullyFaithful) (a : C.Obj) :
    ∀ b, (J.relativeAugApp (D.yoneda (J.obj a)) b).QuasiIso :=
  (J.induced_iff_bar_orthogonal hJ _).2 fun M hm =>
    (acyclic_iff_of_qi _ (yonedaAug_quasiIso M (J.obj a))).mpr (hm a)

/-- A cone between modules in the inducing class remains in the class
(X 2224–2228, Drinfeld's criterion). -/
theorem induced_cone (hJ : J.IsQuasiFullyFaithful) {L N : D.LeftModule} (u : L.Hom N)
    (hL : ∀ b, (J.relativeAugApp L b).QuasiIso) (hN : ∀ b, (J.relativeAugApp N b).QuasiIso) :
    ∀ b, (J.relativeAugApp (LeftModule.cone u) b).QuasiIso :=
  (J.induced_iff_bar_orthogonal hJ _).2 fun M hm =>
    let f := barMap M u
    have left := (J.induced_iff_bar_orthogonal hJ _).1 hL M hm
    have right := (J.induced_iff_bar_orthogonal hJ _).1 hN M hm
    have qi : f.QuasiIso := ⟨fun {x y} _ => (left x).trans (left y).symm,
      fun y => ⟨0, f.mapH.map_zero.trans (right y).symm⟩⟩
    (acyclic_iff_of_qi _ (leftBarCone_quasiIso M u)).mp (f.acyclic_cone qi)

/-- Exhaustive filtrations by old-induced modules preserve the criterion.
Every tested bar cycle has a finite stage (X 2224–2228). -/
theorem induced_of_filtration (hJ : J.IsQuasiFullyFaithful) {L : D.LeftModule}
    (F : L.Filtration) (h : ∀ n b, (J.relativeAugApp (F.stage n) b).QuasiIso) :
    ∀ b, (J.relativeAugApp L b).QuasiIso :=
  (J.induced_iff_bar_orthogonal hJ L).2 fun M hm ξ =>
    let ⟨n, η, he⟩ := (F.test M).exhaustive ξ
    he ▸ (((J.induced_iff_bar_orthogonal hJ _).1 (h n) M hm η) ▸ map_zero _)

/-- In the unnormalized quotient-word model the generator map includes the
original Hom as the zero-contraction words. Its covariant cone satisfies
Drinfeld's induced-cone criterion, without an assumption on that cone
(X 2224–2228, RT-F11 round three). -/
theorem widthWordCone_induced (hJ : J.IsQuasiFullyFaithful) (a b : D.Obj) :
    (J.relativeAugApp (LeftModule.cone ((ε).cofiberIncl.left a)) b).QuasiIso :=
  let u := (ε).left a
  let i := (ε).cofiberIncl.left a
  have test (M : D.RightModule) (hm : ∀ c, (M.obj (J.obj c)).Acyclic) :
      (barTensor M (LeftModule.cone i)).Acyclic :=
    let f := barMap M u
    let p := leftBarCone M u
    have old : (barTensor M (J.induceLeft (J.restrictLeft (D.yoneda a)))).Acyclic :=
      (acyclic_iff_of_qi _ (J.derivedChangeOfRings_quasiIso M _)).mpr
        (barTensor_acyclic_right _ _ hm)
    have hi := coneInclQI f old
    have eqn : (barMap M i).mapH = p.mapH.comp (coneIncl f).mapH :=
      LinearMap.ext fun z =>
        (GComplex.Hom.mapH_congr (ψ := p.comp (coneIncl f))
          (fun x => (zero_add _).symm.trans (congrArg (· + barConeI M u x)
            (map_zero (barConeJ M u)).symm)) z).trans (GComplex.Hom.mapH_comp _ _ _)
    have tested : (barMap M i).QuasiIso :=
      show Function.Bijective (barMap M i).mapH from
        eqn.symm ▸ (show Function.Bijective (p.mapH.comp (coneIncl f).mapH) from
        (leftBarCone_quasiIso M u).comp hi)
    (acyclic_iff_of_qi _ (leftBarCone_quasiIso M i)).mp ((barMap M i).acyclic_cone tested)
  (J.induced_iff_bar_orthogonal hJ _).2 test b

/-- Transfer the word calculation to a projection realizing the unnormalized
word bimodule under the original diagonal. This requires no compatibility
of a sweep with the formal old-object contractions (X 2224–2228). -/
theorem induced_of_widthWordModel (hJ : J.IsQuasiFullyFaithful) (π : DGFunctor D Q)
    (u : Bimodule.Hom W π.quotientDiagonal)
    (hu : ∀ a b, (u.app a b).QuasiIso)
    (unit : ∀ a b z, (u.app a b).f (((ε).cofiberIncl.app a b).f z) = (π.map a b).f z)
    (a b : D.Obj) : (J.relativeAugApp (π.leftCofiber a) b).QuasiIso :=
  let incl := (ε).cofiberIncl.left a
  let g := π.relativeDiagonalMap.left a
  let v := LeftModule.coneComparison incl g
    (Bimodule.Hom.id Δ |>.left a) (u.left a) (unit a)
  have hv c : (v.app c).QuasiIso := coneComparison_quasiIso _ _ _ _ (unit a c)
    ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) (hu a c)
  (J.induced_iff_bar_orthogonal hJ (π.leftCofiber a)).2 (fun M hm =>
    (acyclic_iff_of_qi _ (barMap_quasiIso M v hv)).mp
      ((J.induced_iff_bar_orthogonal hJ _).1 (J.widthWordCone_induced hJ a) M hm)) b

end ExoticS4.DGCat.DGFunctor
