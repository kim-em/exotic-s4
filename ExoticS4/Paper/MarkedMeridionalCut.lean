module

public import ExoticS4.Paper.AnnularComparisonData
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Lasagna.Ball
public import ExoticS4.Lib.Strict.BarUnitTriangle
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceQuasiIso

/-!
# Removing a product collar on the marked meridional disk

At a compatible signed cut of X 1752–1760 and 3982–3993 the target of the
collar contraction is the diagonal trace of the disk used by C9. A rounded
transverse ball gives a coefficient via its signed movie evaluation. The
calculation here begins after cutting and bending to the disk. Identifying
these chains with the geometric self-gluing is the excision step of F 549–576.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedMeridionalCut

open DGCat Strict TensorProduct

variable {k : Type} [Field k] (G : DerivedGluingTheory k) (m : ℕ)

local notation "D" => G.gl2.disk m
local notation "Δ" => Bimodule.diagonal D
set_option backward.isDefEq.respectTransparency false

/-- Contract the extra product collar before reading the meridional trace
(F 572–576). Both occurrences of the diagonal use the specified disk. -/
def contract : GComplex.Hom (Trace.complex ((Δ).tensor Δ)) (Trace.complex Δ) :=
  Trace.mapHom (Bimodule.rightUnitHom Δ)

/-- Removing the collar computes the full normalized disk trace in every
bidegree (X 1752–1756, F 574–576). -/
theorem contract_quasiIso : (contract G m).QuasiIso :=
  Trace.mapHom_quasiIso _ (Bimodule.rightUnitHom_quasiIso Δ)

/-- Removing either of two successive product collars first gives the same
chain map after reassociation, including positive outer bar lengths (F 263–266). -/
theorem contract_twice :
    ((contract G m).comp
        (Trace.mapHom ((Bimodule.rightUnitHom Δ).tensor (Bimodule.Hom.id Δ)))).comp
        (Trace.mapHom (Bimodule.associatorInvHom Δ Δ Δ)) =
      (contract G m).comp
        (Trace.mapHom ((Bimodule.Hom.id Δ).tensor (Bimodule.rightUnitHom Δ))) := by
  simp only [contract, ← Trace.mapHom_comp, Bimodule.rightUnitHom_natural,
    Bimodule.Hom.comp_assoc, Bimodule.rightUnitHom_tensor]

variable {m}

/-- A transverse pair at the inner web contracts to disk composition in its
given order, at the same outer web (F 561–575). -/
theorem contract_pair (a b : (D).Obj) (f : ((D).Hom a b).V) (g : ((D).Hom b a).V) :
    (contract G m).f (Trace.insertZero ((Δ).tensor Δ) a
        ((barPair ((D).coyoneda a) ((Δ).left a) b).f (g ⊗ₜ[k] f))) =
      Trace.insertZero Δ a ((D).compL a b a g f) :=
  (Trace.mapHom_insertZero _ _ _).trans
    (congrArg (Trace.insertZero Δ a) (Bimodule.rightUnitHom_pair Δ a a b g f))

/-- Rounded four-ball fillings at a specified ordered pair of matching webs
(F 1294–1302). -/
abbrev Rounded (a b : Matching m) :=
  Skein G.lasagna.algebra E4 stdOrientation (G.marking.evaluator.round a b).toSurfaceData

/-- Read an actual rounded ball skein in the matching Hom of this disk. The
evaluation, the link labels and the bend all belong to the same theory (F 1294–1302). -/
def unbend (a b : Matching m) :
    Rounded G a b ≃ₗ[k] ((D).Hom (G.gl2.web a) (G.gl2.web b)).H :=
  (Skein.ballEquiv _ _).trans ((G.marking.label _).trans (G.marking.evaluator.bend a b).symm)

/-- At a geometric ball representative the coefficient is computed by the
signed exterior movie with the actual ordered labels (F 1294–1302). -/
theorem unbend_mk (a b : Matching m)
    (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a b)) :
    G.marking.evaluator.bend a b (unbend G a b (Skein.mk B)) =
      G.marking.evaluator.toClosedDiskMovies.op B.geometry
        (PiTensorProduct.tprod k fun i => G.marking.label _ (B.label i)) :=
  (LinearEquiv.apply_symm_apply _ _).trans ((congrArg (G.marking.label _)
    (Skein.ballEquiv_mk B)).trans (G.marking.ball_eq B))

/-- Close the marked transverse ball at its actual matching web (X 1758–1762,
F 263–266). -/
def insertBall (a : Matching m) : Rounded G a a →ₗ[k] (Trace.complex Δ).H :=
  (Trace.insertZeroHom Δ (G.gl2.web a)).mapH ∘ₗ (unbend G a a).toLinearMap

private theorem update_comm {ℓ : FramedLink} (F : BallFilling G.lasagna.algebra.H ℓ)
    {i j : Fin F.n} (h : i ≠ j) (v : G.lasagna.algebra.H (F.link i))
    (w : G.lasagna.algebra.H (F.link j)) :
    (F.updateLabel i v).updateLabel j w = (F.updateLabel j w).updateLabel i v :=
  congrArg (fun labels => { F with label := labels }) (Function.update_comm h v w F.label)

/-- Vary two actual input balls in a fixed exterior, retaining all other
labels. The output is its ordinary signed four-ball skein class (F 1294–1302). -/
def sewLabels (a : Matching m) (F : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a))
    (i j : Fin F.n) (h : i ≠ j) :
    G.lasagna.algebra.H (F.link i) →ₗ[k] G.lasagna.algebra.H (F.link j) →ₗ[k] Rounded G a a :=
  LinearMap.mk₂ k (fun v w => Skein.mk ((F.updateLabel i v).updateLabel j w))
    (fun v v' w => by simp only [update_comm G F h, Skein.mk_updateLabel_add])
    (fun c v w => by simp only [update_comm G F h, Skein.mk_updateLabel_smul])
    (fun v => Skein.mk_updateLabel_add (F.updateLabel i v) j)
    (fun c v => Skein.mk_updateLabel_smul (F.updateLabel i v) j c)

/-- Evaluate a rounded ball at a hole with its specified boundary identification (F 1294–1302). -/
def labelAt (a : Matching m) {ℓ : FramedLink} (h : G.marking.evaluator.round a a = ℓ) :
    Rounded G a a →ₗ[k] G.lasagna.algebra.H ℓ :=
  h ▸ (Skein.ballEval _ (G.marking.evaluator.round a a))

/-- The candidate sewing on the rounded endomorphisms of a web obtained from
a specified exterior with two marked holes. The hole order is part of the
placement. This uses the ordinary skein operation independently of both disk bends. -/
def sewBalls (a : Matching m) (F : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a))
    (i j : Fin F.n) (h : i ≠ j)
    (hi : G.marking.evaluator.round a a = F.link i)
    (hj : G.marking.evaluator.round a a = F.link j) :
    Rounded G a a →ₗ[k] Rounded G a a →ₗ[k] Rounded G a a :=
  (sewLabels G a F i j h).compl₁₂ (labelAt G a hi) (labelAt G a hj)

/-- A signed geometric substitution into the resulting exterior gives the same
meridional insertion with its actual Koszul coefficient (F 203–210, 263–266,
1294–1302). -/
theorem insertBall_subst (a : Matching m)
    {F F' : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)} {i : Fin F.n}
    {B : BallFilling G.lasagna.algebra.H (F.link i)} {ε : ℤˣ} (hB : B.IsInUnitBall)
    (hs : F.SignedSubst G.lasagna.algebra.grade i B F' ε)
    (hv : G.lasagna.algebra.ev B = F.label i) :
    insertBall G a (Skein.mk F) = ((ε : ℤ) : k) • insertBall G a (Skein.mk F') :=
  (congrArg (insertBall G a) (Skein.mk_eq_of_signedSubst hB hs hv)).trans
    ((insertBall G a).map_smul _ _)

/-- The marked pair before contraction. The two rounded fillings are read
independently at the prescribed intermediate web (F 561–575, 1294–1302). -/
def collaredPair (a b : Matching m) (x : Rounded G a b) (y : Rounded G b a) :
    (Trace.complex ((Δ).tensor Δ)).H :=
  let i := G.gl2.web a
  let j := G.gl2.web b
  (Trace.insertZeroHom ((Δ).tensor Δ) i).mapH
    ((barPair ((D).coyoneda i) ((Δ).left i) j).mapH₂ (unbend G b a y) (unbend G a b x))

/-- Two four-ball skeins contribute their ordered disk composite after removing
the collar. The comparison holds on classes, so the representatives may undergo
signed lasagna substitutions independently (F 263–266, 572–576, 1294–1302). -/
theorem contract_collaredPair (a b : Matching m) (x : Rounded G a b) (y : Rounded G b a) :
    (contract G m).mapH (collaredPair G a b x y) =
      (Trace.insertZeroHom Δ (G.gl2.web a)).mapH
        (((D).comp (G.gl2.web a) (G.gl2.web b) (G.gl2.web a)).mapH₂
          (unbend G b a y) (unbend G a b x)) := by
  obtain ⟨f, hf, hx⟩ := GComplex.exists_cls (unbend G a b x)
  obtain ⟨g, hg, hy⟩ := GComplex.exists_cls (unbend G b a y)
  simp only [collaredPair, ← hx, ← hy]
  erw [GComplex.Hom.mapH₂_cls _ hg hf, GComplex.Hom.mapH₂_cls _ hg hf,
    GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (contract_pair G _ _ f g)

section Annulus

variable {A : AnnularTheory k} (C : AnnularComparison G.gl2 A) {P Q : List Bool}
  (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)

/-- Insert the signed ball skein into a specified C9 comparison at this bent
boundary (X 1752–1765, 3982–3993). -/
def closeBall (a : Matching m) :
    Rounded G a a →ₗ[k] (A.Ann.Hom (A.core P) (A.core Q)).H :=
  (C.glue P Q m hm hw).mapH ∘ₗ insertBall G a

/-- Every matching endomorphism class has an ordinary, single-input radial ball
representative with its specified label (F 1294–1302). -/
theorem exists_ball (a b : Matching m)
    (x : ((D).Hom (G.gl2.web a) (G.gl2.web b)).H) :
    ∃ B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a b),
      unbend G a b (Skein.mk B) = x :=
  let v := (G.marking.label _).symm (G.marking.evaluator.bend a b x)
  let B := Filling.radial _ 1 one_pos v
  ⟨B, (congrArg ((G.marking.evaluator.bend a b).symm ∘ G.marking.label _)
    ((Skein.ballEquiv_mk B).trans
      (G.lasagna.algebra.ev_radial _ _ (Filling.radial_isRadial _ _ _ _)))
    ).trans ((congrArg (G.marking.evaluator.bend a b).symm
      ((G.marking.label _).apply_symm_apply _)).trans (LinearEquiv.symm_apply_apply _ _))⟩

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Agreement on the closed transverse ball representatives detects equality
of linear operations on every degree-zero Hom piece of this C9 comparison
(X 1758–1765). -/
theorem ext_on_balls (f g : (A.Ann.Hom (A.core P) (A.core Q)).H →ₗ[k] V)
    (test : ∀ (a : Matching m)
      (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)),
      f (closeBall G C hm hw a (Skein.mk B)) = g (closeBall G C hm hw a (Skein.mk B)))
    {q : ℤ} {x : (A.Ann.Hom (A.core P) (A.core Q)).H}
    (hx : x ∈ (A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q) : f x = g x := by
  refine (show _ ≤ LinearMap.eqLocus f g from iSup_le fun a => ?_)
    (C.closure_span P Q m hm hw q hx)
  rintro _ ⟨u, _, rfl⟩
  obtain ⟨B, hB⟩ := exists_ball G a a u
  apply LinearMap.mem_eqLocus.2
  have ht := test a B
  change f ((C.glue _ _ _ hm hw).mapH ((Trace.insertZeroHom Δ _).mapH
    (unbend G a a (Skein.mk B)))) = g ((C.glue _ _ _ hm hw).mapH
      ((Trace.insertZeroHom Δ _).mapH (unbend G a a (Skein.mk B)))) at ht
  rw [hB] at ht
  simpa only [GComplex.Hom.mapH_comp] using ht

/-- To compare an independently specified stacking map with actual annular
composition in homological degree zero, it suffices to check pairs of rounded
fillings, in stacking order (X 1758–1765, F 263–266). -/
theorem stacking_on_balls {R : List Bool} {n : ℕ} (hn : Q.length + R.length = 2 * n)
    (hv : coreWinding Q = coreWinding R)
    (stack : (A.Ann.Hom (A.core Q) (A.core R)).H →ₗ[k]
      (A.Ann.Hom (A.core P) (A.core Q)).H →ₗ[k] (A.Ann.Hom (A.core P) (A.core R)).H)
    (test : ∀ (a : Matching m) (b : Matching n)
      (X : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a))
      (Y : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round b b)),
      let x := closeBall G C hm hw a (Skein.mk X)
      let y := closeBall G C hn hv b (Skein.mk Y)
      stack y x = (A.Ann.comp _ _ _).mapH₂ y x)
    {i j : ℤ} {x : (A.Ann.Hom (A.core P) (A.core Q)).H}
    {y : (A.Ann.Hom (A.core Q) (A.core R)).H}
    (hx : x ∈ (A.Ann.Hom _ _).Hdeg 0 i) (hy : y ∈ (A.Ann.Hom _ _).Hdeg 0 j) :
    stack y x = (A.Ann.comp _ _ _).mapH₂ y x :=
  ext_on_balls G C hm hw (stack y) ((A.Ann.comp _ _ _).mapH₂ y)
    (fun a X => ext_on_balls G C hn hv (stack.flip _) ((A.Ann.comp _ _ _).mapH₂.flip _)
      (fun b Y => test a b X Y) hy) hx

end Annulus

end ExoticS4.MarkedMeridionalCut
