module

public import ExoticS4.Lib.Homological.DGCat.WidthKanSewing
public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Annular.CutTriangles
public import ExoticS4.Spikes.DiagonalCofiberBimodule

/-!
# The width diagonal in a dg quotient

At X 2224–2228 the two diagonals compare as bimodules. We use the covariant
module criterion of Drinfeld, *DG quotients of DG categories*, Proposition 1.4
and the following remark. For each source, the cone of the map on Hom
complexes is induced from the killed subcategory. The induction counit on
that cone detects this property. All tests below involve only images of
original objects, so they also apply after a quasi-fully faithful enlargement.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

open Strict Bimodule GComplex

variable {k : Type} [Field k] {C D Q : DGCat k} (J : DGFunctor C D) (π : DGFunctor D Q)

private theorem pullAcyclic {A B : GComplex k} (f : GComplex.Hom A B)
    (hf : f.QuasiIso) (h : B.Acyclic) : A.Acyclic :=
  fun x => hf.1 ((h (f.mapH x)).trans (map_zero _).symm)

private theorem pushAcyclic {A B : GComplex k} (f : GComplex.Hom A B)
    (hf : f.QuasiIso) (h : A.Acyclic) : B.Acyclic :=
  fun y => let ⟨x, hx⟩ := hf.2 y
           hx ▸ (h x ▸ map_zero f.mapH)

private theorem composeQI {A B T : GComplex k} (f : GComplex.Hom A B)
    (g : GComplex.Hom B T) (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso :=
  show Function.Bijective (g.comp f).mapH from
    (show (g.comp f).mapH = g.mapH.comp f.mapH from LinearMap.ext (GComplex.Hom.mapH_comp g f)) ▸
      hg.comp hf

local notation "Δ" => diagonal D
local notation "W" => J.widthCofiber (diagonal D)

/-- A primitive for the identity of an old object contracts maps into its image.
This verifies the vanishing test on *all* quotient Hom degrees (X 2226–2228). -/
theorem quotientHom_acyclic_of_id_boundary (d : Q.Obj) (h : ∃ u, (Q.Hom d d).d u = Q.id d)
    (a : Q.Obj) : (Q.Hom a d).Acyclic :=
  let ⟨u, hu⟩ := h
  acyclic_of_cycles_bound fun x hx =>
    ⟨Q.compL a d d u x, by simp only [Q.d_compL, hu, hx, map_zero, add_zero, Q.id_compL]⟩

/-- A closed degree-zero smaller-stage bar word with zero composition and
nonzero homology gives a nonboundary in bidegree `(-1,q)` of the width Hom.
This includes the one-separator zero composite tested in RT-F11 at X 2227. -/
theorem widthCofiber_negative_class (a b : D.Obj) (q : ℤ)
    (x : ((((Δ).restrictTarget J).tensor (ofFunctor J)).obj a b).V)
    (hx : ((((Δ).restrictTarget J).tensor (ofFunctor J)).obj a b).d x = 0)
    (deg : x ∈ ((((Δ).restrictTarget J).tensor (ofFunctor J)).obj a b).deg 0 q)
    (nonzero : ((((Δ).restrictTarget J).tensor (ofFunctor J)).obj a b).cls x hx ≠ 0)
    (zero : ((J.widthCounit Δ).app a b).f x = 0) :
    ∃ z ∈ ((W).obj a b).deg (-1) q, ∃ hz : ((W).obj a b).d z = 0,
      ((W).obj a b).cls z hz ≠ 0 :=
  let f := (J.widthCounit Δ).app a b
  have closed : (cone f).d (x, 0) = 0 := by simp [f, hx, zero]
  ⟨(x, 0), (mem_cone_deg f).2 ⟨by simpa using deg, zero_mem _⟩, closed, fun h =>
    nonzero ((Spikes.R19.coneConnecting_cls f x 0 closed).symm.trans
      ((congrArg (Spikes.R19.coneConnecting f) h).trans (map_zero _)))⟩

/-- A right test vanishing on the old objects annihilates every cap recovered by
the old induction counit (Drinfeld 1.4, X 2226–2228). -/
theorem bar_acyclic_of_induced (M : D.RightModule) (L : D.LeftModule)
    (hM : ∀ c, (M.obj (J.obj c)).Acyclic)
    (hL : ∀ d, (J.relativeAugApp L d).QuasiIso) : (barTensor M L).Acyclic :=
  pushAcyclic (barMap M (J.relativeAug L)) (barMap_quasiIso M _ hL)
    (pullAcyclic (J.derivedChangeOfRings M (J.restrictLeft L))
      (J.derivedChangeOfRings_quasiIso M _) (barTensor_acyclic_right _ _ hM))

/-- Tensor the arrow from the original diagonal to quotient Homs with the
width cofiber. The relative Hom cone is killed by this test, even when the
quotient creates Homs in negative degree (X 2226–2228). -/
theorem quotientMap_tensor_width_quasiIso (hJ : J.IsQuasiFullyFaithful)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso) (a b : D.Obj) :
    (((π.relativeDiagonalMap).tensor (Hom.id W)).app a b).QuasiIso :=
  composeQI _ _
    (barMap_quasiIso_of_cone ((W).right b) (π.relativeDiagonalMap.left a)
      (J.bar_acyclic_of_induced _ (π.leftCofiber a)
        (fun c => J.widthDiagonal_acyclic_from_image hJ c b) (induced a)))
    (barMapRight_quasiIso ((Hom.id W).right b) _ fun c =>
      (GComplex.Hom.id ((W).obj c b)).quasiIso_of_bijective Function.bijective_id)

/-- Inclusion of the target is a quasi-isomorphism if the source is acyclic. -/
theorem coneInclQI {A B : GComplex k} (f : GComplex.Hom A B) (hA : A.Acyclic) :
    (coneIncl f).QuasiIso :=
  ⟨(injective_iff_map_eq_zero _).2 fun _ hx =>
    let ⟨y, hy⟩ := exists_mapH_eq_of_coneIncl f hx
    hy ▸ (hA y ▸ map_zero f.mapH),
   fun x => (Spikes.R19.exact_coneIncl_coneConnecting f x).1 (hA _)⟩

/-- With a coefficient vanishing on old objects, inclusion of the original
diagonal into the width cofiber induces an equivalence after tensoring
(X 2226–2228). -/
theorem widthIncl_test_quasiIso (L : D.LeftModule) (hL : ∀ c, (L.obj (J.obj c)).Acyclic)
    (b : D.Obj) :
    (barMapRight ((J.widthCounit Δ).cofiberIncl.right b) L).QuasiIso :=
  let f := (J.widthCounit Δ).right b
  let u := barMapRight ((J.widthCounit Δ).cofiberIncl.right b) L
  let v := rightBarCone f L
  have hv := v.quasiIso_of_bijective (rightBarCone_bijective f L)
  have hc := coneInclQI (barMapRight f L)
    (pullAcyclic (J.widthInducedComparison L b) (J.widthInducedComparison_quasiIso L b)
      (barTensor_acyclic _ _ hL))
  have he : v.mapH ∘ u.mapH = (coneIncl (barMapRight f L)).mapH := funext fun x =>
    (GComplex.Hom.mapH_comp v u x).symm.trans
      (GComplex.Hom.mapH_congr (Annular.rightBarCone_inclusion f L) x)
  (Function.Bijective.of_comp_iff' hv _).mp
    (he.symm ▸ (show Function.Bijective (coneIncl (barMapRight f L)).mapH from hc))

/-- The restricted quotient diagonal maps into the common bar resolution
after resolving its right unit. This uses the acyclicity of the actual Hom
complexes into killed objects (X 2226–2228). -/
theorem quotient_tensor_widthIncl_quasiIso
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic) (a b : D.Obj) :
    (((Hom.id π.quotientDiagonal).tensor (J.widthCounit Δ).cofiberIncl).app a b).QuasiIso :=
  composeQI _ _
    (barMap_quasiIso _ ((Hom.id π.quotientDiagonal).left a) fun _ =>
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
    (J.widthIncl_test_quasiIso (π.quotientDiagonal.left a) (kills a) b)

private def homogeneousEquiv {A B : GComplex k} (f : GComplex.Hom A B)
    (hf : f.QuasiIso) (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  let u := f.mapH.restrict (p := A.Hdeg h q) (q := B.Hdeg h q) (fun _ => f.mapH_mem_Hdeg)
  LinearEquiv.ofBijective u ⟨fun _ _ eqn => Subtype.ext (hf.1 (congrArg Subtype.val eqn)), by
    rintro ⟨η, hη⟩
    obtain ⟨ξ, he⟩ := hf.2 η
    refine ⟨⟨A.HProj (h,q) ξ, A.HProj_mem (h,q) ξ⟩, Subtype.ext ?_⟩
    change f.mapH (A.HProj (h,q) ξ) = η
    rw [f.mapH_HProj, he]
    obtain ⟨⟨x, hx⟩, deg, rfl⟩ := hη
    exact B.cls_congr _ _ (B.proj_of_mem (h,q) deg)⟩

/-- The diagonal comparison in each individual bidegree of quotient Homs.
In particular it carries every extra negative-degree class, with its quantum
grading, through all four bimodule quasi-isomorphisms (X 2224–2228). -/
@[no_expose] def widthQuotientHomDegree (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (a b : D.Obj) (h q : ℤ) :
    ((W).obj a b).Hdeg h q ≃ₗ[k] (Q.Hom (π.obj a) (π.obj b)).Hdeg h q :=
  (homogeneousEquiv _ (leftUnitHom_quasiIso W a b) h q).symm ≪≫ₗ
    homogeneousEquiv _ (J.quotientMap_tensor_width_quasiIso π hJ induced a b) h q ≪≫ₗ
    (homogeneousEquiv _ (J.quotient_tensor_widthIncl_quasiIso π kills a b) h q).symm ≪≫ₗ
    homogeneousEquiv _ (rightUnitHom_quasiIso π.quotientDiagonal a b) h q

/-- Pair an objectwise bimodule equivalence with both specified caps (X 2226–2228). -/
def testedEquiv {P T : Bimodule D D} (f : P.Hom T)
    (hf : ∀ a b, (f.app a b).QuasiIso) (M : D.RightModule) (L : D.LeftModule) :
    (barTensor M (P.tensorLeft L)).H ≃ₗ[k] (barTensor M (T.tensorLeft L)).H :=
  LinearEquiv.ofBijective _ (barMap_quasiIso M (f.tensorLeft L) fun b =>
    barMapRight_quasiIso (f.right b) L fun a => hf a b)

set_option maxHeartbeats 1500000 in
-- Comparing the iterated bar module types unfolds both residual actions.
/-- The zigzag of strict bimodule maps is
`W ← Δ ⊗ W → Q ⊗ W ← Q ⊗ Δ → Q`, with both instances of `Q` restricted
along the quotient. Pair all four arrows before taking homology (X 2224–2228). -/
def widthQuotientDiagonalPairing (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) :
    (barTensor M ((W).tensorLeft L)).H ≃ₗ[k]
      (barTensor M (π.quotientDiagonal.tensorLeft L)).H :=
  (testedEquiv (leftUnitHom W) (leftUnitHom_quasiIso W) M L).symm ≪≫ₗ
    testedEquiv (π.relativeDiagonalMap.tensor (Hom.id W))
      (J.quotientMap_tensor_width_quasiIso π hJ induced) M L ≪≫ₗ
    (testedEquiv ((Hom.id π.quotientDiagonal).tensor (J.widthCounit Δ).cofiberIncl)
      (J.quotient_tensor_widthIncl_quasiIso π kills) M L).symm ≪≫ₗ
    testedEquiv (rightUnitHom π.quotientDiagonal) (rightUnitHom_quasiIso _) M L

/-- Replacing the dg quotient by a quasi-fully faithful dg completion preserves
the comparison, including on the two Kan-extended caps (X 2224–2228). -/
def widthPairingCompletedQuotient {T : DGCat k} (ι : DGFunctor Q T)
    (hι : ι.IsQuasiFullyFaithful) (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) :
    (barTensor M ((W).tensorLeft L)).H ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).H :=
  let hz := (π.comp ι).quotientSewing_zigzag M L
  J.widthQuotientDiagonalPairing π hJ kills induced M L ≪≫ₗ
    testedEquiv (π.postcomposeDiagonal ι) (fun a b => hι (π.obj a) (π.obj b)) M L ≪≫ₗ
    LinearEquiv.ofBijective _ hz.1 ≪≫ₗ (LinearEquiv.ofBijective _ hz.2).symm

end ExoticS4.DGCat.DGFunctor
