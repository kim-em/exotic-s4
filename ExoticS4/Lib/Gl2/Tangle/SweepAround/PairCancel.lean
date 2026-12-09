/- The cancellation of two opposite crossings at any site (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalReindex
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign

/-!
# Two opposite crossings of parallel strands

A positive crossing above a negative crossing of the same two strands is a bigon beside parallel
strands, up to a change of cuts. The inverse of its cancellation is the transpose, with the sign
minus one at the two turnbacks.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool Equiv Diagram ReidemeisterDiagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

private theorem TransposeSign.id (X : Mat_ (FoamCat P k C)) :
    TransposeSign (𝟙 X) (𝟙 X) (fun _ => 1) := by
  intro i j σ τ
  rw [one_mul]
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self]
    have h : ((X.X i).web.proj : Matrix _ _ R).transpose = (X.X i).web.proj := by
      rw [Web.proj, Matrix.diagonal_transpose]
    exact congrFun₂ h σ τ
  · have h₁ : ((𝟙 X : X ⟶ X) j i).val τ σ = 0 :=
      congrArg (fun a : X.X j ⟶ X.X i => a.val τ σ) (Mat_.id_apply_of_ne X j i (Ne.symm h))
    have h₂ : ((𝟙 X : X ⟶ X) i j).val σ τ = 0 :=
      congrArg (fun a : X.X i ⟶ X.X j => a.val σ τ) (Mat_.id_apply_of_ne X i j h)
    exact h₁.trans h₂.symm

/-- Replace the sign by an equal one. -/
theorem TransposeSign.congr {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M} {s t : M.ι → R}
    (h : TransposeSign f g s) (e : ∀ i, s i = t i) : TransposeSign f g t :=
  fun i j σ τ => (h i j σ τ).trans (congrArg (· * _) (e i))

/-- Changing the signs of the resolutions preserves every label. -/
theorem preserves_signs {T : Type*} (X : Mat_ (FoamCat P k C)) (ε : X.ι → ℤˣ) (t : X.ι → T) :
    Preserves t t (Cx.signs X ε) := by
  intro i j h
  by_contra hn
  have hij : i ≠ j := fun e => hn (congrArg t e)
  have e := Cx.signs_comp ε (𝟙 X) i j
  rw [Category.comp_id, Mat_.id_apply_of_ne _ _ _ hij, smul_zero] at e
  exact h e

/-- Changing the signs of the resolutions is its own transposed inverse. -/
theorem TransposeSign.signs (X : Mat_ (FoamCat P k C)) (ε : X.ι → ℤˣ) :
    TransposeSign (Cx.signs X ε) (Cx.signs X ε) (fun _ => 1) := by
  intro i j σ τ
  have e (i j : X.ι) : Cx.signs X ε i j = ε i • (𝟙 X : X ⟶ X) i j := by
    have e := Cx.signs_comp ε (𝟙 X) i j
    rwa [Category.comp_id] at e
  by_cases h : i = j
  · subst h
    have hi := TransposeSign.id X i i σ τ
    rcases Int.units_eq_one_or (ε i) with hε | hε
    · rw [e, hε, one_smul]
      exact hi
    · rw [e, hε, Units.neg_smul, one_smul, one_mul]
      exact congrArg Neg.neg (hi.trans (one_mul _))
  · have z {i j : X.ι} (h : i ≠ j) : Cx.signs X ε i j = 0 := by
      rw [e, Mat_.id_apply_of_ne _ _ _ h, smul_zero]
    rw [z h, z (Ne.symm h)]
    exact (mul_zero _).symm

/-- The two strands whose crossings form a bigon. -/
def pairSide (b : Bool) : Bool := !b

/-- A crossing of two parallel strands, positive for `true` and negative for `false`. -/
def twoCrossing (positive : Bool) : Diagram P k Bool :=
  match positive with
  | true => .positive FoamCat.swapArcs false true Bool.false_ne_true
  | false => .negative (Vertical.strands (C := Bool)) false true Bool.false_ne_true

/-- The arcs of the two crossings and of the bigon. -/
def pairArcs : Bool ⊕ Bool ≃ Bool ⊕ Bool := sumCongr Equiv.boolNot (Equiv.refl Bool)

private theorem viaEmbedding_finite {C E : Type} [Fintype C] [DecidableEq E] (θ : Perm C)
    (f : C ↪ E) : θ.viaEmbedding f = θ.viaFintypeEmbedding f := by
  refine Equiv.ext fun x => ?_
  by_cases h : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    rw [θ.viaEmbedding_apply, θ.viaFintypeEmbedding_apply_image]
  · rw [θ.viaEmbedding_apply_of_notMem f x h, θ.viaFintypeEmbedding_apply_notMem_range f h]

/-- The first smoothing of the two stacked crossings. -/
def pairWeb : Web Bool (Bool ⊕ Bool) :=
  Vertical.web pairSide (Web.smoothing true) (Web.smoothing false)

/-- The first smoothing of the bigon, with its incoming ends exchanged. -/
def bigonWeb : Web Bool (Bool ⊕ Bool) := (Web.bigonResolution true true).reglue (swap false true)

theorem pairWeb_next (x : Bool ⊕ Bool) :
    bigonWeb.next (pairArcs x) = pairArcs (pairWeb.next x) := by
  simp only [pairWeb, bigonWeb, Vertical.web, Web.bigonResolution, Web.tensor, Web.reglue,
    Web.reindex, viaEmbedding_finite]
  decide +revert

theorem pairWeb_out (c : Bool) : bigonWeb.out c = pairArcs (pairWeb.out c) := by decide +revert

/-- A positive crossing above a negative one is the bigon, with its incoming ends exchanged. -/
def pairReordering : (Vertical.stack pairSide (twoCrossing (P := P) (k := k) true)
    (twoCrossing false)).Reordering (.reglue (swap false true) parallelBigon) where
  left := .refl _
  right := .refl _
  arc := pairArcs
  smoothing := by
    have h := (relabel_eq_iff (X := (⟨Bool ⊕ Bool, pairWeb, 0 + -1 + 0⟩ : FoamCat P k Bool))
      (Y := ⟨Bool ⊕ Bool, bigonWeb, 0 + -1 + 0⟩) pairArcs).mpr ⟨pairWeb_next, pairWeb_out, rfl⟩
    exact h
  crossing := Equiv.refl (Unit ⊕ Unit)
  pair := by
    rintro (_ | _)
    · exact Sym2.eq_swap
    · rfl
  base := by rintro (_ | _) <;> rfl

/-- The sign property of a change of cuts and of the order of the crossings. -/
theorem TransposeSign.reordering {D E : Diagram P k C} (ρ : D.Reordering E) :
    TransposeSign ρ.iso.hom.f ρ.iso.inv.f (fun _ => 1) := by
  have h := (TransposeSign.recut ρ.recut).comp (TransposeSign.signs E.complex.X ρ.sign)
    (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (one_mul _))

theorem preserves_reordering {T : Type*} {D E : Diagram P k C} (ρ : D.Reordering E)
    {s : D.complex.X.ι → T} {t : E.complex.X.ι → T} (h : ∀ i, s i = t (ρ.vertex i)) :
    Preserves s t ρ.iso.hom.f :=
  (preserves_recut ρ.recut h).comp (preserves_signs E.complex.X ρ.sign t)

private theorem strands_web : (Web.smoothing true).reglue (swap false true) =
    Vertical.strandsWeb Bool := by
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  simp only [Web.reglue, viaEmbedding_finite]
  decide +revert

/-- The two strands left after the removal of the bigon. -/
def pairStrands : CubeRecut (Diagram.reglue (swap false true) (r2Strands (P := P) (k := k))).complex
    (strandsDiagram (C := Bool)).complex :=
  (CubeRecut.absorbReglue FoamCat.swapArcs (swap false true)).trans
    (CubeRecut.single (.identify (by
      exact congrArg (fun w => (⟨Bool, w, 0⟩ : FoamCat P k Bool)) strands_web)) 0)

/-- A positive crossing above a negative one cancels. -/
def pairCancel : Cx.HEquiv (Vertical.stack pairSide (twoCrossing (P := P) (k := k) true)
    (twoCrossing false)).complex (strandsDiagram (C := Bool)).complex :=
  (Cx.HEquiv.ofIso pairReordering.iso).trans
    (((DiagramContext.reglue (swap false true) .hole).mapHEquiv
      (X := parallelBigon) (Y := r2Strands) ReidemeisterThree.bigonEquiv).trans
        (Cx.HEquiv.ofIso pairStrands.iso))

/-- The resolutions of the two crossings. -/
def pairState (i : (Vertical.stack pairSide (twoCrossing (P := P) (k := k) true)
    (twoCrossing false)).complex.X.ι) : Bool × Bool := pairReordering.vertex i

/-- The cancellation of two crossings has the sign minus one at the two turnbacks. -/
theorem pairCancel_sign : TransposeSign (pairCancel (P := P) (k := k)).hom.f pairCancel.inv.f
    (fun i => FoamCat.RII.Parallel.turnbackSign (pairState i)) := by
  have h₁ := TransposeSign.reordering (pairReordering (P := P) (k := k))
  have h₂ := (TransposeSign.bigon (P := P) (k := k)).map
    (DiagramContext.reglue (swap false true) .hole)
  have h₃ := TransposeSign.recut (pairStrands (P := P) (k := k))
  have h₄ := h₂.comp h₃ (t := fun _ => 1) fun _ _ _ => rfl
  have h₅ := h₁.comp h₄ (t := fun i => FoamCat.RII.Parallel.turnbackSign (pairState i) * 1)
    (preserves_reordering _ fun _ => rfl)
  intro i j σ τ
  exact (h₅ i j σ τ).trans (congrArg (· * _) ((one_mul _).trans (mul_one _)))

/-- The cancellation vanishes unless both crossings are turnbacks or neither is. -/
theorem pairCancel_support :
    Preserves (fun i => (pairState (P := P) (k := k) i).1 ≠ (pairState i).2) (fun _ => True)
      (pairCancel (P := P) (k := k)).hom.f := by
  have h : Preserves (fun p : Bool × Bool => p.1 ≠ p.2) (fun _ => True)
      (ReidemeisterThree.bigonEquiv (P := P) (k := k)).hom.f := fun p j hp =>
    eq_true fun e => hp (FoamCat.RII.Parallel.eq_zero_of_not_palindromic (P := P) (k := k) e).2
  exact (preserves_reordering pairReordering fun _ => rfl).comp
    ((preserves_localState h (DiagramContext.reglue (swap false true) .hole)).comp
      (preserves_recut pairStrands fun _ => rfl))

theorem pairState_eq (i j : Bool) : pairState (P := P) (k := k) (i, j) = (i, j) := by
  cases i <;> cases j <;> rfl

section Site
open Vertical
variable {S : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] (e : C ≃ Bool ⊕ S)
  (t : S → Bool)

/-- A crossing of two of the strands, beside the other ones. -/
def siteCrossing (positive : Bool) : Diagram P k C :=
  .close e.toEmbedding (.tensor (twoCrossing positive) (strandsDiagram (C := S)))

omit [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] in
private theorem siteStrands_web : (((strandsWeb Bool).tensor (strandsWeb S)).reindex
    e.toEmbedding).relabel e.symm = strandsWeb C := by
  refine Web.ext (Equiv.ext fun c => ?_) (Function.Embedding.ext fun c => ?_)
  · have h (x : Bool ⊕ S) : ((strandsWeb Bool).tensor (strandsWeb S)).next x = x := by
      rcases x with x | x <;> rfl
    exact (congrArg e.symm (h (e c))).trans (e.symm_apply_apply c)
  · have h (x : Bool ⊕ S) : ((strandsWeb Bool).tensor (strandsWeb S)).out x = x := by
      rcases x with x | x <;> rfl
    exact (congrArg e.symm (h (e c))).trans (e.symm_apply_apply c)

/-- Parallel strands beside each other, with all cuts renumbered. -/
def siteStrands : CubeRecut (Diagram.close e.toEmbedding
      (.tensor (strandsDiagram (P := P) (k := k) (C := Bool)) (strandsDiagram (C := S)))).complex
    (strandsDiagram (C := C)).complex where
  vertex := Equiv.prodPUnit Unit
  term _ := (FoamCat.WebRecut.relabel (⟨Bool ⊕ S, ((strandsWeb Bool).tensor (strandsWeb S)).reindex
      e.toEmbedding, 0 + 0⟩ : FoamCat P k C) e.symm).then (.identify (by
    exact congrArg (fun w => (⟨C, w, 0⟩ : FoamCat P k C)) (siteStrands_web e)))
  degree _ := rfl
  edge i j := by
    have h₁ : (Diagram.close e.toEmbedding (.tensor (strandsDiagram (P := P) (k := k) (C := Bool))
        (strandsDiagram (C := S)))).complex.d i j = 0 := not_not.mp fun h =>
      absurd (Cx.d_deg _ i j h) (by change ¬ ((0 : ℤ) + 0 = 0 + 0 + 1); decide)
    rw [h₁]
    exact Limits.zero_comp.trans Limits.comp_zero.symm

omit [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
theorem interchange_sign (q : C → Bool) (A A' : Diagram P k C) (F F' : Diagram P k S) :
    TransposeSign (interchange q t A F A' F').hom.f (interchange q t A F A' F').inv.f
      (fun _ => 1) :=
  ((TransposeSign.recut (interchangeRecut q t A F A' F')).comp
    (TransposeSign.signs ((stack q A A').tensor (stack t F F')).complex.X (koszul q t A F A' F'))
      (t := fun _ => 1) fun _ _ _ => rfl).congr fun _ => one_mul _

omit [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
theorem interchange_preserves (q : C → Bool) (A A' : Diagram P k C) (F F' : Diagram P k S)
    {T : Type*} (g : A.complex.X.ι × A'.complex.X.ι → T) :
    Preserves (fun i : (A.complex.X.ι × F.complex.X.ι) × (A'.complex.X.ι × F'.complex.X.ι) =>
        g (i.1.1, i.2.1))
      (fun i : (A.complex.X.ι × A'.complex.X.ι) × (F.complex.X.ι × F'.complex.X.ι) => g i.1)
      (interchange q t A F A' F').hom.f :=
  (preserves_recut (interchangeRecut q t A F A' F') (fun _ => rfl)).comp
    (preserves_signs ((stack q A A').tensor (stack t F F')).complex.X (koszul q t A F A' F')
      (fun i : (A.complex.X.ι × A'.complex.X.ι) × (F.complex.X.ι × F'.complex.X.ι) => g i.1))

/-- Cancel two diagrams beside parallel strands. -/
def besideCancel {A A' : Diagram P k Bool} (q : Bool → Bool)
    (u : Cx.HEquiv (stack q A A').complex (strandsDiagram (C := Bool)).complex) :
    Cx.HEquiv (stack (Sum.elim q t ∘ e) (.close e.toEmbedding (.tensor A strandsDiagram))
      (.close e.toEmbedding (.tensor A' strandsDiagram))).complex
        (strandsDiagram (C := C)).complex :=
  (Cx.HEquiv.ofIso (reindexRecut (Sum.elim q t) e _ _).iso).trans
    (((DiagramContext.close e.toEmbedding .hole).mapHEquiv
        (X := stack (Sum.elim q t) (.tensor A strandsDiagram) (.tensor A' strandsDiagram))
        (Y := .tensor (stack q A A') (stack t strandsDiagram strandsDiagram))
        (Cx.HEquiv.ofIso (interchange q t _ _ _ _))).trans
      (((DiagramContext.close e.toEmbedding (.left .hole
          (stack t strandsDiagram strandsDiagram))).mapHEquiv u).trans
        (((DiagramContext.close e.toEmbedding (.right strandsDiagram .hole)).mapHEquiv
            (X := stack t strandsDiagram strandsDiagram) (Y := strandsDiagram)
            (Cx.HEquiv.ofIso (unitBelow t strandsDiagram).iso.symm)).trans
          (Cx.HEquiv.ofIso (siteStrands e).iso))))

/-- Parallel strands beside a cancellation do not change its sign. -/
theorem besideCancel_sign {A A' : Diagram P k Bool} (q : Bool → Bool)
    {u : Cx.HEquiv (stack q A A').complex (strandsDiagram (C := Bool)).complex}
    {g : A.complex.X.ι × A'.complex.X.ι → R} (hu : TransposeSign u.hom.f u.inv.f g) :
    TransposeSign (besideCancel e t q u).hom.f (besideCancel e t q u).inv.f
      (fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1)) := by
  let F : Diagram P k S := strandsDiagram
  have h₁ := TransposeSign.recut (reindexRecut (Sum.elim q t) e (A.tensor F) (A'.tensor F))
  have h₃ := (interchange_sign t q A A' F F).map (DiagramContext.close e.toEmbedding .hole)
  have h₄ := hu.map (DiagramContext.close e.toEmbedding (.left .hole (stack t F F)))
  have h₅ := (TransposeSign.recut_inverse (unitBelow t F)).map
    (X := stack t F F) (Y := F) (φ := (unitBelow t F).iso.inv) (ψ := (unitBelow t F).iso.hom)
    (DiagramContext.close e.toEmbedding (.right (strandsDiagram (C := Bool)) .hole))
  have h₆ := TransposeSign.recut (siteStrands (P := P) (k := k) e)
  have k₅ := (h₅.comp h₆ (t := fun _ => 1) fun _ _ _ => rfl).congr (t := fun _ => 1)
    fun _ => one_mul _
  have k₄ := (h₄.comp k₅ (t := fun _ => 1) fun _ _ _ => rfl).congr
    (t := fun i : (A.complex.X.ι × A'.complex.X.ι) × (Unit × Unit) => g i.1) fun _ => mul_one _
  have p₃ := preserves_localState (interchange_preserves t q A A' F F g)
    (DiagramContext.close e.toEmbedding .hole)
  have k₃ := (h₃.comp k₄ p₃).congr
    (t := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    fun _ => one_mul _
  exact (h₁.comp k₃
    (t := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    (preserves_recut _ fun _ => rfl)).congr fun _ => one_mul _

/-- Parallel strands beside a cancellation do not change its support. -/
theorem besideCancel_support {A A' : Diagram P k Bool} (q : Bool → Bool)
    {u : Cx.HEquiv (stack q A A').complex (strandsDiagram (C := Bool)).complex}
    {g : A.complex.X.ι × A'.complex.X.ι → Prop} (hu : Preserves g (fun _ => True) u.hom.f) :
    Preserves (fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
      (fun _ => True) (besideCancel e t q u).hom.f := by
  let F : Diagram P k S := strandsDiagram
  have h₁ := preserves_recut (reindexRecut (Sum.elim q t) e (A.tensor F) (A'.tensor F))
    (s := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    (t := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    fun _ => rfl
  have h₂ := preserves_localState (interchange_preserves t q A A' F F g)
    (DiagramContext.close e.toEmbedding .hole)
  have h₃ := preserves_localState hu
    (DiagramContext.close e.toEmbedding (.left .hole (stack t F F)))
  exact h₁.comp (h₂.comp (h₃.comp (Preserves.comp (t := fun _ => True) (fun _ _ _ => rfl)
    fun _ _ _ => rfl)))

end Site

end ExoticS4.Gl2.Tangle.SweepAround
