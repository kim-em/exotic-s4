/-
Full-cofiber change of rings for diagram (13.1), X l.8017–8038.
-/
module

public import ExoticS4.Lib.Algebra.ShearModule
public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.Survival
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Strict.BarComposeMap
public import ExoticS4.Lib.Strict.RelativeFubini

/-! # The two full-cofiber sewing comparisons -/

@[expose] public section

namespace ExoticS4.Handles

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {U V F G : DGCat k}

section CommonCut

variable {J E : DGCat k} (jE : J.DGFunctor E) (jU : J.DGFunctor U) (f : U.DGFunctor V)

/-- The local map on coefficients with the cut on the source. The target
uses the same placement followed by the seam replacement (X l.8031–8034). -/
def replaceLocalLast :
    Bimodule.Hom (Bimodule.ofFunctor jU)
      ((Bimodule.ofFunctor (jU.comp f)).restrictTarget f) where
  app a b := f.map (jU.obj a) b
  natural_right a b c x g := f.map_comp (jU.obj a) (jU.obj b) c (jU.map a b |>.f g) x
  natural_left a b c g x := f.map_comp (jU.obj a) b c x g

/-- Change the terminal factor of the full cut bar. The strict bimodule map
preserves the residual exterior action, including any slot placed there
(X l.8031–8037). -/
noncomputable def replaceCutLast :
    Bimodule.Hom (((Bimodule.diagonal E).restrictTarget jE).tensor (Bimodule.ofFunctor jU))
      (((Bimodule.diagonal E).restrictTarget jE).tensor
        ((Bimodule.ofFunctor (jU.comp f)).restrictTarget f)) :=
  (Bimodule.Hom.id _).tensor (replaceLocalLast jU f)

/-- The local map in the reflected reading, with the cut on the target
(X l.8037–8038). -/
def replaceLocalFirst :
    Bimodule.Hom ((Bimodule.diagonal U).restrictTarget jU)
      (((Bimodule.diagonal V).restrictTarget (jU.comp f)).restrictSource f) where
  app a b := f.map a (jU.obj b)
  natural_right a b c x g := f.map_comp a b (jU.obj c) g x
  natural_left a b c g x := f.map_comp a (jU.obj b) (jU.obj c) x ((jU.map b c).f g)

/-- Change the initial coefficient on the whole reflected cut bar, leaving
the exterior factor and its action in place (X l.8037–8038). -/
noncomputable def replaceCutFirst :
    Bimodule.Hom (((Bimodule.diagonal U).restrictTarget jU).tensor (Bimodule.ofFunctor jE))
      ((((Bimodule.diagonal V).restrictTarget (jU.comp f)).restrictSource f).tensor
        (Bimodule.ofFunctor jE)) :=
  (replaceLocalFirst jU f).tensor (Bimodule.Hom.id _)

/-- The length-zero word in the forward reading carries the original local
map with the exterior coefficient unchanged (X l.8032–8036). -/
theorem replaceCutLast_pair (e : E.Obj) (u : U.Obj) (j : J.Obj)
    (x : (U.Hom (jU.obj j) u).V) (y : (E.Hom e (jE.obj j)).V) :
    ((replaceCutLast jE jU f).app e u).f
      ((barPair ((Bimodule.ofFunctor jU).right u)
        (((Bimodule.diagonal E).restrictTarget jE).left e) j).f (x ⊗ₜ y)) =
    (barPair ((Bimodule.ofFunctor (jU.comp f)).right (f.obj u))
      (((Bimodule.diagonal E).restrictTarget jE).left e) j).f
      ((f.map (jU.obj j) u).f x ⊗ₜ y) :=
  Bimodule.Hom.tensor_pair (Bimodule.Hom.id ((Bimodule.diagonal E).restrictTarget jE))
    (replaceLocalLast jU f) e u j x y

/-- The length-zero word in the reflected reading carries the same map on
the first coefficient (X l.8037–8038). -/
theorem replaceCutFirst_pair (u : U.Obj) (e : E.Obj) (j : J.Obj)
    (x : (U.Hom u (jU.obj j)).V) (y : (E.Hom (jE.obj j) e).V) :
    ((replaceCutFirst jE jU f).app u e).f
      ((barPair ((Bimodule.ofFunctor jE).right e)
        (((Bimodule.diagonal U).restrictTarget jU).left u) j).f (y ⊗ₜ x)) =
    (barPair ((Bimodule.ofFunctor jE).right e)
      (((Bimodule.diagonal V).restrictTarget (jU.comp f)).left (f.obj u)) j).f
      (y ⊗ₜ (f.map u (jU.obj j)).f x) :=
  Bimodule.Hom.tensor_pair (replaceLocalFirst jU f)
    (Bimodule.Hom.id (Bimodule.ofFunctor jE)) u e j y x

open Bimodule in
private theorem replaceCutLast_app (e : E.Obj) (u : U.Obj) :
    (replaceCutLast jE jU f).app e u =
      barMapRight ((replaceLocalLast jU f).right u) (((diagonal E).restrictTarget jE).left e) :=
  GComplex.Hom.ext (LinearMap.ext fun x =>
    congrArg (barMapRight ((replaceLocalLast jU f).right u)
      (((diagonal E).restrictTarget jE).left e)).f (barMapV_id ((ofFunctor jU).right u) x))

open Bimodule in
private theorem replaceCutFirst_app (u : U.Obj) (e : E.Obj) :
    (replaceCutFirst jE jU f).app u e =
      barMap ((ofFunctor jE).right e) ((replaceLocalFirst jU f).left u) :=
  GComplex.Hom.ext (LinearMap.ext fun x =>
    barMapRight_id ((Hom.id (ofFunctor jE)).right e) (fun _ _ => rfl)
      ((((diagonal V).restrictTarget (jU.comp f)).restrictSource f).left u)
      ((barMap ((ofFunctor jE).right e) ((replaceLocalFirst jU f).left u)).f x))

open Bimodule in
/-- On the common cut, the full cofiber of the terminal replacement is
computed by putting the local cofiber in the same bar (X l.8035–8037). -/
theorem replaceCutLast_cofiber (e : E.Obj) (u : U.Obj) :
    ∃ q : GComplex.Hom
      ((((diagonal E).restrictTarget jE).tensor (replaceLocalLast jU f).cofiber).obj e u)
      ((replaceCutLast jE jU f).cofiber.obj e u), q.QuasiIso := by
  let L := ((diagonal E).restrictTarget jE).left e
  let φ := (replaceLocalLast jU f).right u
  change ∃ q : GComplex.Hom (barTensor (RightModule.cone φ) L)
    (GComplex.cone ((replaceCutLast jE jU f).app e u)), q.QuasiIso
  rw [replaceCutLast_app]
  exact ⟨rightBarCone φ L, (rightBarCone φ L).quasiIso_of_bijective (rightBarCone_bijective φ L)⟩

open Bimodule in
/-- In the reflected reading the cone of the full cut map is compared
with the bar on the local left-module cone (X l.8037–8038). -/
theorem replaceCutFirst_cofiber (u : U.Obj) (e : E.Obj) :
    ∃ q : GComplex.Hom ((replaceCutFirst jE jU f).cofiber.obj u e)
      (((replaceLocalFirst jU f).cofiber.tensor (ofFunctor jE)).obj u e), q.QuasiIso := by
  let M := (ofFunctor jE).right e
  let φ := (replaceLocalFirst jU f).left u
  change ∃ q : GComplex.Hom (GComplex.cone ((replaceCutFirst jE jU f).app u e))
    (barTensor M (LeftModule.cone φ)), q.QuasiIso
  rw [replaceCutFirst_app]
  exact ⟨leftBarCone M φ, leftBarCone_quasiIso M φ⟩

/-- The regular augmentation evaluates the old local representable after
extension of scalars, sending it to the new representable (X l.8031–8035). -/
noncomputable def extendLocalLast :
    Bimodule.Hom ((Bimodule.ofFunctor jU).tensor (Bimodule.ofFunctor f))
      (Bimodule.ofFunctor (jU.comp f)) where
  app a b := Bimodule.leftUnit (Bimodule.ofFunctor f) (jU.obj a) b
  natural_right a b c x g :=
    (Bimodule.leftUnitHom (Bimodule.ofFunctor f)).natural_right (jU.obj a) (jU.obj b) c x
      ((jU.map a b).f g)
  natural_left a b c g x :=
    (Bimodule.leftUnitHom (Bimodule.ofFunctor f)).natural_left (jU.obj a) b c g x

/-- The regular augmentation for extension on the opposite side (X l.8037–8038). -/
noncomputable def extendLocalFirst :
    Bimodule.Hom (((Bimodule.diagonal V).restrictTarget f).tensor
      ((Bimodule.diagonal U).restrictTarget jU))
      ((Bimodule.diagonal V).restrictTarget (jU.comp f)) where
  app a b := Bimodule.rightUnit ((Bimodule.diagonal V).restrictTarget f) a (jU.obj b)
  natural_right a b c x g :=
    (Bimodule.rightUnitHom ((Bimodule.diagonal V).restrictTarget f)).natural_right
      a b (jU.obj c) x g
  natural_left a b c g x :=
    (Bimodule.rightUnitHom ((Bimodule.diagonal V).restrictTarget f)).natural_left
      a (jU.obj b) (jU.obj c) ((jU.map b c).f g) x

open Bimodule in
/-- Extension of scalars on the terminal factor of the full common-cut bar
computes replacement of that factor in the same bar (X l.8031–8035). -/
noncomputable def extendCutLast :
    Hom ((((diagonal E).restrictTarget jE).tensor (ofFunctor jU)).tensor (ofFunctor f))
      (((diagonal E).restrictTarget jE).tensor (ofFunctor (jU.comp f))) :=
  ((Hom.id _).tensor (extendLocalLast jU f)).comp (associatorHom _ _ _)

open Bimodule in
/-- The reflected extension of scalars uses the right regular augmentation,
keeping the same exterior (X l.8037–8038). -/
noncomputable def extendCutFirst :
    Hom (((diagonal V).restrictTarget f).tensor
        (((diagonal U).restrictTarget jU).tensor (ofFunctor jE)))
      (((diagonal V).restrictTarget (jU.comp f)).tensor (ofFunctor jE)) :=
  ((extendLocalFirst jU f).tensor (Hom.id _)).comp (associatorInvHom _ _ _)

private theorem compose_quasiIso {A B C : GComplex k} {u : GComplex.Hom A B}
    {v : GComplex.Hom B C} (hu : u.QuasiIso) (hv : v.QuasiIso) : (v.comp u).QuasiIso := by
  change Function.Bijective (v.comp u).mapH
  rw [show (v.comp u).mapH = v.mapH.comp u.mapH from LinearMap.ext (v.mapH_comp u)]
  exact hv.comp hu

open Bimodule in
/-- The bar preserves objectwise quasi-isomorphisms on the two coefficient
bimodules (X l.8033–8034). -/
private theorem tensor_quasiIso {A B C : DGCat k} {P P' : Bimodule A B}
    {Q Q' : Bimodule B C} (φ : Hom P P') (ψ : Hom Q Q')
    (hφ : ∀ a b, (φ.app a b).QuasiIso) (hψ : ∀ b c, (ψ.app b c).QuasiIso)
    (a : A.Obj) (c : C.Obj) : ((φ.tensor ψ).app a c).QuasiIso :=
  compose_quasiIso (barMap_quasiIso (Q.right c) (φ.left a) (hφ a))
    (barMapRight_quasiIso (ψ.right c) (P'.left a) (fun b => hψ b c))

open Bimodule in
/-- The regular augmentation and bar reassociation give the full
extension-of-scalars equivalence, naturally in the exterior factor
(X l.8031–8035). -/
theorem extendCutLast_quasiIso (a : E.Obj) (b : V.Obj) :
    ((extendCutLast jE jU f).app a b).QuasiIso :=
  compose_quasiIso (associatorHom_quasiIso _ _ _ a b)
    (tensor_quasiIso (Hom.id _) (extendLocalLast jU f)
      (fun _ _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
      (fun j v => leftUnitHom_quasiIso (ofFunctor f) (jU.obj j) v) a b)

open Bimodule in
/-- The same chain-level equivalence holds after reversing the reading
(X l.8037–8038). -/
theorem extendCutFirst_quasiIso (a : V.Obj) (b : E.Obj) :
    ((extendCutFirst jE jU f).app a b).QuasiIso :=
  compose_quasiIso (barAssocInv_quasiIso _ _ _ a b)
    (tensor_quasiIso (extendLocalFirst jU f) (Hom.id _)
      (fun v j => rightUnitHom_quasiIso ((diagonal V).restrictTarget f) v (jU.obj j))
      (fun _ _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) a b)

end CommonCut

/-- The central two-sided bar of C and S over J, with its two maps into A.
The length-zero comparison sends a pair of units to the common unit. This
pins the bimodule comparison to the specified extensions (X l.5476–5482). -/
structure CentralExtension {J C S A : DGCat k} (jS : J.DGFunctor S) (jC : J.DGFunctor C)
    (sA : S.DGFunctor A) (cA : C.DGFunctor A) where
  square : jS.comp sA = jC.comp cA
  /-- The bimodule realization of the central tensor on the indicated cut. -/
  bar : Bimodule.Hom
    (((Bimodule.diagonal S).restrictTarget jS).tensor (Bimodule.ofFunctor jC))
    ((Bimodule.ofFunctor sA).restrictTarget cA)
  bar_qi : ∀ s c, (bar.app s c).QuasiIso
  unit_pair : ∀ j, HEq
    ((bar.app (jS.obj j) (jC.obj j)).f
      ((barPair ((Bimodule.ofFunctor jC).right (jC.obj j))
        (((Bimodule.diagonal S).restrictTarget jS).left (jS.obj j)) j).f
        (C.id (jC.obj j) ⊗ₜ S.id (jS.obj j))))
    (A.id (sA.obj (jS.obj j)))

/-- A bar comparison for one seam replacement. The cut square identifies the
same local map in the sewn arrow. Both maps compare entire cofibers, naturally
for the exterior actions on the sewn bank (including every arrow in the image
of a retained slot). See X l.8031–8038. -/
structure SewnCofibers (f : U.DGFunctor V) (g : F.DGFunctor G) where
  /-- Place the old local seam in the source sewing. -/
  source : U.DGFunctor F
  /-- Place the new local seam in the target sewing. -/
  target : V.DGFunctor G
  square : source.comp g = f.comp target
  /-- Both sewn algebras are read on the same cut and with the same exterior
  factor, with the full local algebra substituted only on the local bank. -/
  cut : DGCat k
  /-- The portion of the sewing outside the seam replacement. -/
  exterior : DGCat k
  /-- Place the cut collars on the exterior bank. -/
  cutToExterior : cut.DGFunctor exterior
  /-- Place the cut collars on the seam bank before replacement. -/
  cutToLocal : cut.DGFunctor U
  /-- The exterior action in the source sewing. -/
  exteriorSource : exterior.DGFunctor F
  /-- The exterior action in the target sewing. -/
  exteriorTarget : exterior.DGFunctor G
  exterior_square : exteriorSource.comp g = exteriorTarget
  /-- The bar with the old local seam factor. -/
  sourceBar : CentralExtension cutToExterior cutToLocal exteriorSource source
  /-- The bar with the new local seam factor on the same cut. -/
  targetBar : CentralExtension cutToExterior (cutToLocal.comp f) exteriorTarget target
  source_surj : Function.Surjective source.obj
  /-- Induce the local left cofiber along the source placement. -/
  left : Bimodule.Hom (f.relativeCofiber.tensor (Bimodule.ofFunctor source))
    (g.relativeCofiber.restrictSource source)
  left_qi : ∀ a b, (left.app a b).QuasiIso
  /-- Induce the local right cofiber along the reflected source placement. -/
  right : Bimodule.Hom (((Bimodule.diagonal F).restrictTarget source).tensor f.relativeCofiber)
    (g.relativeCofiber.restrictTarget source)
  right_qi : ∀ a b, (right.app a b).QuasiIso
  /-- The unit word is the original map of cones in the commuting square. -/
  left_unit : ∀ a b (x : (U.Hom a b).V) (y : (V.Hom (f.obj a) (f.obj b)).V),
    HEq ((left.app a (source.obj b)).f
      ((barPair ((Bimodule.ofFunctor source).right (source.obj b)) (f.leftCofiber a) b).f
        (F.id (source.obj b) ⊗ₜ (x, y))))
      ((source.map a b).f x, (target.map (f.obj a) (f.obj b)).f y)
  right_unit : ∀ a b (x : (U.Hom a b).V) (y : (V.Hom (f.obj a) (f.obj b)).V),
    HEq ((right.app (source.obj a) b).f
      ((barPair (f.rightCofiber b) (((Bimodule.diagonal F).restrictTarget source).left
        (source.obj a)) a).f ((x, y) ⊗ₜ F.id (source.obj a))))
      ((source.map a b).f x, (target.map (f.obj a) (f.obj b)).f y)

/-- A slot that acts through the unchanged exterior of the common bar,
X l.7997–8014, 8031–8038. -/
def SewnCofibers.Retains {Z : DGCat k} {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (slot : Z.DGFunctor F) : Prop :=
  ∃ place : Z.DGFunctor P.exterior, place.comp P.exteriorSource = slot

/-- X l.8034–8037, applied to the left module of the full cofiber. Its zigzag
uses the bar of the bimodule comparison and the canonical reassociation. -/
theorem SewnCofibers.left_test {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (a : U.Obj) (T : F.RightModule) :
    GComplex.QuasiIsomorphic (barTensor (P.source.restrictRight T) (f.leftCofiber a))
      (barTensor T (g.leftCofiber (P.source.obj a))) :=
  ⟨_, P.source.derivedChangeOfRings T (f.leftCofiber a), barMap T (P.left.left a),
    P.source.derivedChangeOfRings_quasiIso T (f.leftCofiber a),
    barMap_quasiIso T (P.left.left a) (P.left_qi a)⟩

private noncomputable def restrictLeftAug (i : U.DGFunctor F) (T : F.LeftModule) :
    (Bimodule.contractLeft T ((Bimodule.diagonal F).restrictTarget i)).Hom (i.restrictLeft T) where
  app a := coyonedaAug T (i.obj a)
  natural a b f x :=
    LinearMap.congr_fun (coyonedaAug_post T (i.obj a) (i.obj b) ((i.map a b).f f)) x

/-- X l.8037–8038, applied to the reflected full cofiber. The comparison uses
the left representable augmentation after reassociation. -/
theorem SewnCofibers.right_test {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (a : U.Obj) (T : F.LeftModule) :
    GComplex.QuasiIsomorphic (barTensor (f.rightCofiber a) (P.source.restrictLeft T))
      (barTensor (g.rightCofiber (P.source.obj a)) T) :=
  let Q := (Bimodule.diagonal F).restrictTarget P.source
  let L := f.rightCofiber a
  let α := Bimodule.relativeFubiniInv L Q T
  let β := barMap L (restrictLeftAug P.source T)
  have hα' := Bimodule.barAssocInv_quasiIso (Bimodule.ofLeftModule T) Q
    (Bimodule.ofRightModule L) (scalarObj k) (scalarObj k)
  have hβ := barMap_quasiIso L (restrictLeftAug P.source T)
    (fun b => coyonedaAug_quasiIso T (P.source.obj b))
  have hmap : (β.comp α).mapH = β.mapH.comp α.mapH :=
    LinearMap.ext (GComplex.Hom.mapH_comp β α)
  ⟨_, β.comp α, barMapRight (P.right.right a) T,
    show Function.Bijective (β.comp α).mapH from
      hmap.symm ▸ ⟨hβ.1.comp hα'.1, hβ.2.comp hα'.2⟩,
    barMapRight_quasiIso (P.right.right a) T (fun b => P.right_qi b a)⟩

/-- Once the full-cofiber comparisons are supplied, restriction of a connective
test proves strictness of the sewn arrow on both sides (X l.8034–8038). -/
theorem SewnCofibers.strict {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (h : f.IsStrict) : g.IsStrict := by
  intro b
  obtain ⟨a, rfl⟩ := P.source_surj b
  exact ⟨fun T hT => GComplex.CohGE.of_quasiIsomorphic
    (P.left_test a T) ((h a).1 (P.source.restrictRight T) (fun c => hT (P.source.obj c))),
    fun T hT => GComplex.CohGE.of_quasiIsomorphic
      (P.right_test a T) ((h a).2 (P.source.restrictLeft T) (fun c => hT (P.source.obj c)))⟩

section TransverseGauge

open GComplex ShearModule

/-- For one selected cuff, a transverse gauge class cannot die in the cofiber of the
fiber-axis inclusion. In the cuff application, `V` is the negative eigenspace of simultaneous
reversal, and `D` represents the slope shears there. The degree-one image of the fiber-axis
inclusion lies in the fixed submodule for the fiber slope (X l.5688–5704). -/
theorem transverseGauge_ne_zero_in_cofiber {k : Type} [Field k] {A B : GComplex k}
    (i : GComplex.Hom A B) {V : Submodule k B.H} (D : ShearPair k V) (h2 : IsUnit (2 : k))
    (p q r s : ℤ) (hdet : IsUnit ((p * s - q * r : ℤ) : k))
    (fiber : ∀ y ∈ A.Hδ 1, ∃ z : V,
      z ∈ LinearMap.ker (D.slopeShear p q ^ 2 - 1) ∧ (z : B.H) = i.mapH y)
    {x : V} (hx : (x : B.H) ∈ B.Hδ 1)
    (htrans : x ∈ LinearMap.ker (D.slopeShear r s ^ 2 - 1)) (hne : x ≠ 0) :
    (coneIncl i).mapH (x : B.H) ≠ 0 := by
  intro killed
  obtain ⟨y, hy⟩ := exists_mapH_eq_of_coneIncl i killed
  obtain ⟨y', hy', hxy'⟩ := i.exists_mem_Hδ_of_mapH_mem (hy.symm ▸ hx)
  obtain ⟨z, hz, hzx⟩ := fiber y' hy'
  have hzx' : z = x := Subtype.ext (hzx.trans (hxy'.trans hy))
  have hboth := Submodule.mem_inf.mpr ⟨hzx' ▸ hz, htrans⟩
  exact hne (by rwa [fixedSpace_sq_inf_eq_bot_of_isUnit_det D h2 p q r s hdet,
    Submodule.mem_bot] at hboth)

/-- For the axis change at one cuff, the transverse class survives extension to the relative
bar. Its length-zero stage is the cofiber of the fiber-axis inclusion. The bound on the
positive-length layers rules out boundaries from higher stages (X l.5692–5713, 8019–8023). -/
theorem transverseGauge_ne_zero_in_relativeBar {A B Q : GComplex k}
    (i : GComplex.Hom A B) (K : Q.Filtration)
    (zeroStage : GComplex.Hom (cone i) (K.stage 0)) (hzeroStage : zeroStage.QuasiIso)
    (layers : ∀ n, (cone (K.next n)).CohGE 1)
    {V : Submodule k B.H} (D : ShearPair k V) (h2 : IsUnit (2 : k))
    (p q r s : ℤ) (hdet : IsUnit ((p * s - q * r : ℤ) : k))
    (fiber : ∀ y ∈ A.Hδ 1, ∃ z : V,
      z ∈ LinearMap.ker (D.slopeShear p q ^ 2 - 1) ∧ (z : B.H) = i.mapH y)
    {x : V} (hx : (x : B.H) ∈ B.Hδ 1)
    (htrans : x ∈ LinearMap.ker (D.slopeShear r s ^ 2 - 1)) (hne : x ≠ 0) :
    ((K.incl 0).comp (zeroStage.comp (coneIncl i))).mapH (x : B.H) ≠ 0 := by
  intro killed
  apply transverseGauge_ne_zero_in_cofiber i D h2 p q r s hdet fiber hx htrans hne
  apply hzeroStage.1
  rw [map_zero]
  apply K.incl_zero_injective layers _ (zeroStage.mapH_mem_Hδ ((coneIncl i).mapH_mem_Hδ hx))
  simpa only [Hom.mapH_comp, LinearMap.comp_apply] using killed

end TransverseGauge

end ExoticS4.Handles
