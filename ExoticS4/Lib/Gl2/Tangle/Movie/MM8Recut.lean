/- Diagram contexts and finite recuts for MM8 (Bar-Natan Fig. 12; ETW Lemma 4.14). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoParallel

/-!
# MM8 contexts and low-crossing recuts

In the reversed-regular grouped chart (`MM8.reversed_regular_axis`,
`MM8.curl_crossing`), the three crossings at the triple point have signs
`(+, -, -)` in `121` order (`leftSigned true false false`) and `(-, -, +)` in
`212` order (`rightSigned true false false`). Closing the leftmost strand
(`0 : Fin 3`) turns the middle `1-` crossing of `2- 1- 2+` into a negative R1
curl inside a parallel R2 bigon, and turns `(1+, 1-)` of `1+ 2- 1-` into an
antiparallel R2 bigon beside the negative crossing `2-`.

This file defines all five `DiagramContext` placements and constructs the
explicit finite `FoamCat.WebRecut` chain isomorphisms `e0`, `e4`, and `e1`.
The eight-vertex cube recuts `e2` and `e3` live in `MM8CubeRecut.lean`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieTool.MM8Recut

open CategoryTheory Equiv ReidemeisterDiagram ReidemeisterThree
open scoped Web

/-- The reversed-regular MM8 triple has crossing signs `(+, -, -)` matching
`leftSigned true false false` and `rightSigned true false false`. -/
theorem reversed_axis_signs {d : ℝ} (hd : 0 < d) :
    let v := deriv (ExoticS4.Movie.ExceptionalBranchMovies.strand
      ExoticS4.Movie.ExceptionalBranchMovies.MM8Movie.branchHeight (2 * d ^ 2) (d ^ 2))
    0 < ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, -1) (v d) ∧
    ExoticS4.Movie.ExceptionalQuadruple.planarDet (v d) (v (-d)) < 0 ∧
    ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, -1) (v (-d)) < 0 := by
  have hr := ExoticS4.Gl2.Tangle.Movie.MM8.reversed_regular_axis hd
  have hc := ExoticS4.Gl2.Tangle.Movie.MM8.curl_crossing (2 * d ^ 2) d
  refine ⟨hr.2.2.2, ?_, hr.2.2.1⟩
  rw [hc]
  nlinarith [pow_pos hd 3]

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A single straight strand with no internal cuts and zero quantum shift. -/
def straightWire : FoamCat P k Unit :=
  ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩

/-- A negative crossing on two strands with oriented smoothing `twoArcs`. -/
def twoNeg : Diagram P k Bool :=
  .negative FoamCat.twoArcs false true Bool.false_ne_true

/-- A positive crossing on two strands with oriented smoothing `twoArcs`. -/
def twoPos : Diagram P k Bool :=
  .positive FoamCat.swapArcs false true Bool.false_ne_true

/-- Retained cuts for vertical stacking of two-strand diagrams (restricted from `Fin 3`). -/
def stack2Boundary : Bool ↪ Bool ⊕ Bool :=
  ⟨fun b => bif b then .inl true else .inr false, by decide⟩

/-- Vertical stacking of two-strand diagrams matching `{2, 1} ⊂ Fin 3`. -/
def stack2 (upper lower : Diagram P k Bool) : Diagram P k Bool :=
  Diagram.compose (Equiv.sumComm Bool Bool) stack2Boundary upper lower

/-- Boundary embedding placing the straight regular strand on `false` and the
Whitney strand on `true`. -/
def directEmb : Bool ↪ Unit ⊕ Unit :=
  ⟨fun b => bif b then .inr () else .inl (), by decide⟩

/-- Exterior for the direct negative R1 move on the Whitney strand (`true`)
beside the straight regular strand (`false`). -/
def directContext : DiagramContext P k Unit Bool :=
  .close directEmb (.right (.flat straightWire) .hole)

/-- Exterior for the parallel R2 move on the two strands, swapping incoming ends
so `r2Strands` becomes two straight strands. -/
def parallelContext : DiagramContext P k Bool Bool :=
  .reglue (swap false true) .hole

/-- Boundary embedding for the middle R1 layer, placing the hole on `false`
(middle strand `2 : Fin 3`) and the straight strand on `true` (`1 : Fin 3`). -/
def middleEmb : Bool ↪ Unit ⊕ Unit :=
  ⟨fun b => bif b then .inr () else .inl (), by decide⟩

/-- Two-strand middle layer holding a curl or strand on `false` beside a wire on `true`. -/
def middleLayerContext : DiagramContext P k Unit Bool :=
  .close middleEmb (.left .hole (.flat straightWire))

/-- Context placing the middle R1 site between `twoNeg` (`2-`) and `twoPos` (`2+`). -/
def middleR1Context : DiagramContext P k Unit Bool :=
  .close stack2Boundary (.reglue (Equiv.sumComm Bool Bool)
    (.left (.close stack2Boundary (.reglue (Equiv.sumComm Bool Bool)
      (.right twoNeg middleLayerContext))) twoPos))

/-- Closure of cut `0 : Fin 3`, retaining `false ↦ 2` (middle) and `true ↦ 1` (right). -/
def closeZeroEmb : Bool ↪ Fin 3 :=
  ⟨fun b => bif b then 1 else 2, by decide⟩

/-- Exterior closing the leftmost braid strand `0 : Fin 3` around the mixed R3 disk. -/
def closeZeroContext : DiagramContext P k (Fin 3) Bool :=
  .close closeZeroEmb .hole

/-- Incoming-end permutation gluing the antiparallel bigon `(1+, 1-)` beside `twoNeg` (`2-`). -/
def antiPerm : Perm (Bool ⊕ Bool) where
  toFun
    | .inl false => .inr false
    | .inl true => .inl false
    | .inr false => .inl true
    | .inr true => .inr true
  invFun
    | .inl false => .inl true
    | .inl true => .inr false
    | .inr false => .inl false
    | .inr true => .inr true
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- Retained boundary cuts for `antiR2Context`. -/
def antiEmb : Bool ↪ Bool ⊕ Bool :=
  ⟨fun b => bif b then .inr true else .inl true, by decide⟩

/-- Exterior placing the antiparallel bigon `(1+, 1-)` beside the negative crossing `2-`. -/
def antiR2Context : DiagramContext P k Bool Bool :=
  .close antiEmb (.reglue antiPerm (.left .hole twoNeg))

/-- Sign factor `±1` for Koszul braiding across transposed crossing factors. -/
def parity (odd : Bool) : ℤ := if odd then -1 else 1

/-- Scale a foam isomorphism by `±1` according to a parity bit. -/
def signIso {C : Type} {X Y : FoamCat P k C} (odd : Bool) (e : X ≅ Y) : X ≅ Y :=
  if odd then
    { hom := -e.hom
      inv := -e.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  else e

/-- The matrix of a signed isomorphism scales by `parity`. -/
theorem signIso_hom_val {C : Type} {X Y : FoamCat P k C} (odd : Bool) (e : X ≅ Y) :
    (signIso odd e).hom.val = (parity odd : R) • e.hom.val := by
  cases odd <;> simp [signIso, parity, FoamCat.neg_val]

/-- The inverse matrix of a signed isomorphism scales by the same `parity`. -/
theorem signIso_inv_val {C : Type} {X Y : FoamCat P k C} (odd : Bool) (e : X ≅ Y) :
    (signIso odd e).inv.val = (parity odd : R) • e.inv.val := by
  cases odd <;> simp [signIso, parity, FoamCat.neg_val]

/-- Post-composing a foam morphism with an object-equality cylinder on the same arc
type preserves its matrix entries. -/
theorem comp_webEq_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W W' : Web C E} (n : ℤ) (h : W = W')
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (congrArg (fun V : Web C E =>
      (⟨E, V, n⟩ : FoamCat P k C)) h)).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- Post-composing with an equality cylinder fixing `E` (allowing both `W` and `n` to vary)
preserves its matrix entries. -/
theorem comp_webShiftEq_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W W' : Web C E} {n n' : ℤ} (hW : W = W') (hn : n = n')
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (show (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, W', n'⟩ by rw [hW, hn])).val =
      f.val := by
  cases hW; cases hn
  exact congrArg Subtype.val (Category.comp_id f)

/-- An equality cylinder on a fixed arc type has the target web projector as its matrix. -/
theorem webEq_val {C E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web C E} {n : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, W', n⟩) :
    (eqToHom h).val = W'.proj := by
  cases h
  rfl

/-- Transport helper for computing matrix entries of `eqToHom hX.symm ≫ f ≫ eqToHom hY`. -/
theorem transport_hom_val {C E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {X Y : FoamCat P k C} {W : Web C E} {W' : Web C F} {n n' : ℤ}
    (hX : X = ⟨E, W, n⟩) (hY : Y = ⟨F, W', n'⟩) (f : X ⟶ Y) (M : Matrix (E → Bool) (F → Bool) R)
    (h : ∀ σ τ, f.val (σ ∘ cast (congrArg FoamCat.E hX))
      (τ ∘ cast (congrArg FoamCat.E hY)) = M σ τ) :
    (eqToHom hX.symm ≫ f ≫ eqToHom hY).val = M := by
  cases hX; cases hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact funext fun σ => funext fun τ => h σ τ

/-- Differential of a stacked two-strand diagram. -/
theorem stack2_d_apply (U V : Diagram P k Bool)
    (u u' : U.complex.X.ι) (v v' : V.complex.X.ι) :
    (stack2 U V).complex.d (u, v) (u', v') =
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map (U.complex.d u u') ((𝟙 V.complex.X) v v') +
          FoamCat.tensor.map (U.complex.sgn u u') (V.complex.d v v'))) := rfl

/-! ### Recut `e0`: `parallelContext(r2Strands)` [shift -1] ≅ `directContext(negativeStrand)` -/

/-- Source web of `e0`: two straight strands on `Bool`. -/
def e0SrcWeb : Web Bool Bool :=
  (Web.smoothing true).reglue (swap false true)

/-- Target web of `e0`: straight strand beside `curlStrand`. -/
def e0TgtWeb : Web Bool (Unit ⊕ Bool) :=
  ((⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).tensor
    ((Web.smoothing true).reindex FoamCat.curlEmb)).reindex directEmb

/-- Successor table of `e0SrcWeb`: both strands are straight. -/
theorem e0SrcWeb_next (b : Bool) : e0SrcWeb.next b = b :=
  (Web.reglue_next_out (Web.smoothing true) (swap false true) b).trans (by cases b <;> rfl)

/-- Arc relabeling from one subdivision of `e0SrcWeb` to `e0TgtWeb`. -/
def e0Labels : Option Bool ≃ Unit ⊕ Bool where
  toFun
    | some false => .inl ()
    | some true => .inr false
    | none => .inr true
  invFun
    | .inl () => some false
    | .inr false => some true
    | .inr true => none
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (⟨⟩ | (_ | _)) <;> rfl

/-- Subdividing the `true` strand of `e0SrcWeb` gives `e0TgtWeb`. -/
theorem e0_web : (e0SrcWeb.subdivide true).relabel e0Labels = e0TgtWeb := by
  apply Web.ext
  · apply Equiv.ext
    rintro (⟨⟩ | (_ | _)) <;>
      simp [e0SrcWeb_next, e0TgtWeb, e0Labels, Web.relabel, Web.subdivide, Web.surgery,
        Web.addCircle, Web.reindex, Web.tensor, Web.smoothing, FoamCat.curlEmb, directEmb,
        swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- Source object of `e0` with quantum shift `-1`. -/
def e0SrcObj : FoamCat P k Bool := ⟨Bool, e0SrcWeb, -1⟩

/-- Target object of `e0` with quantum shift `-1`. -/
def e0TgtObj : FoamCat P k Bool := ⟨Unit ⊕ Bool, e0TgtWeb, -1⟩

/-- Finite 1-subdivision `WebRecut` for `e0`. -/
def e0Program : FoamCat.WebRecut (e0SrcObj (P := P) (k := k)) e0TgtObj :=
  let X := e0SrcObj (P := P) (k := k)
  (FoamCat.WebRecut.subdivide X true).then
    ((FoamCat.WebRecut.relabel (X.subdivide true) e0Labels).then
      (.identify (congrArg (fun W : Web Bool (Unit ⊕ Bool) =>
        (⟨Unit ⊕ Bool, W, (-1 : ℤ)⟩ : FoamCat P k Bool)) e0_web)))

/-- Vertex bijection for `e0`. -/
def e0Vertex : Unit ≃ Unit × Unit where
  toFun _ := ((), ())
  invFun _ := ()
  left_inv _ := rfl
  right_inv := fun ⟨(), ()⟩ => rfl

/-- Constructed `CubeRecut` for `e0` (0 crossings, trivial differential square). -/
def e0 : CubeRecut
    ((FoamCat.shiftCx (-1)).obj ((parallelContext (P := P) (k := k)).plug r2Strands).complex)
    ((directContext (P := P) (k := k)).plug negativeStrand).complex where
  vertex := e0Vertex
  term _ := e0Program
  degree _ := rfl
  edge := fun ⟨⟩ ⟨⟩ => by
    have h1 : ((FoamCat.shiftCx (-1)).obj
        ((parallelContext (P := P) (k := k)).plug r2Strands).complex).d () () = 0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
        (((FoamCat.shiftCx (-1)).obj
          ((parallelContext (P := P) (k := k)).plug r2Strands).complex).d_deg () () h)
    have h2 : ((directContext (P := P) (k := k)).plug negativeStrand).complex.d ((), ()) ((), ()) =
        0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
        (((directContext (P := P) (k := k)).plug negativeStrand).complex.d_deg ((), ()) ((), ()) h)
    erw [h1, h2]
    simp only [Limits.zero_comp, Limits.comp_zero]

/-- State extension computed by `e0`. -/
def extendE0 (σ : Bool → Bool) : Unit ⊕ Bool → Bool
  | .inl () => σ false
  | .inr _ => σ true

/-- Exact matrix entries of `e0Program`. -/
theorem e0Program_val (σ : Bool → Bool) (τ : Unit ⊕ Bool → Bool) :
    (e0Program (P := P) (k := k)).iso.hom.val σ τ = Web.chi (τ = extendE0 σ) := by
  dsimp [e0Program, FoamCat.WebRecut.iso]
  rw [← Category.assoc, comp_webEq_val (-1) e0_web]
  change (e0SrcWeb.insertMat true ⬝ (e0SrcWeb.subdivide true).relabelMat e0Labels) σ τ = _
  rw [Web.insertMat_mul_apply]
  have ha : e0SrcWeb.Adm σ := fun p hp => (hp ⟨p, rfl⟩).elim
  simp only [Web.subdivide_adm, Web.relabelMat, Web.extend, ha, true_and, Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, e0Labels, extendE0,
    Function.comp_def]
  grind

/-- Exact inverse matrix entries of `e0Program`. -/
theorem e0Program_inv_val (τ : Unit ⊕ Bool → Bool) (σ : Bool → Bool) :
    (e0Program (P := P) (k := k)).iso.inv.val τ σ = Web.chi (τ = extendE0 σ) := by
  have hadm (s : Bool → Bool) : e0SrcWeb.Adm s := fun p hp => (hp ⟨p, rfl⟩).elim
  have h1 : (e0Program (P := P) (k := k)).iso.inv.val =
      (e0TgtWeb.proj ⬝ (((e0SrcWeb.subdivide true).relabelMat e0Labels).transpose ⬝
        (e0SrcWeb.insertMat true).transpose)) := by
    dsimp [e0Program, FoamCat.WebRecut.iso, FoamCat.relabelIso, FoamCat.subdivisionIso]
    simp only [FoamCat.comp_val, FoamCat.homMk_val]
    rw [webEq_val (congrArg (fun W : Web Bool (Unit ⊕ Bool) =>
      (⟨Unit ⊕ Bool, W, (-1 : ℤ)⟩ : FoamCat P k Bool)) e0_web).symm]
    rw [e0_web, Matrix.mul_assoc]
    rfl
  rw [h1, Web.proj, Matrix.diagonal_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ ∘ e0Labels)]
  · rw [← e0_web, Web.relabel_adm]
    simp only [Matrix.transpose_apply, Web.relabelMat, Web.insertMat, Web.eq_extend_iff,
      Web.subdivide_adm, Web.chi_mul_chi, hadm, true_and]
    apply Web.chi_congr
    simp [funext_iff, Sum.forall, Bool.forall_bool, e0Labels, extendE0, Function.comp_def]
    grind
  · intro x _ hx
    simp [Matrix.transpose_apply, Web.relabelMat, Web.chi, Ne.symm hx]
  · simp

/-! ### Recut `e4`: `directContext(negativeCurl)` ≅ `antiR2Context(r2Strands)` -/

/-- Source web of `e4` at resolution `j : Bool`. -/
def e4SrcWeb (j : Bool) : Web Bool (Unit ⊕ Bool) :=
  ((⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).tensor
    ((Web.smoothing j).reindex FoamCat.curlEmb)).reindex directEmb

/-- Target web of `e4` at resolution `j : Bool`. -/
def e4TgtWeb (j : Bool) : Web Bool (Bool ⊕ Bool) :=
  (((Web.smoothing true).tensor (Web.smoothing j)).reglue antiPerm).reindex antiEmb

/-- Successor table of `e4TgtWeb j`. -/
theorem e4TgtWeb_next (j : Bool) (p : Bool ⊕ Bool) :
    (e4TgtWeb j).next p = match p with
      | .inl false => .inr j
      | .inl true => .inl true
      | .inr false => .inl false
      | .inr true => .inr (!j) := by
  rcases p with ((_ | _) | (_ | _))
  · exact (Web.reglue_next_out ((Web.smoothing true).tensor (Web.smoothing j))
      antiPerm (.inl false)).trans (by cases j <;> rfl)
  · exact (Web.reglue_next_out ((Web.smoothing true).tensor (Web.smoothing j))
      antiPerm (.inl true)).trans (by cases j <;> rfl)
  · exact (Web.reglue_next_out ((Web.smoothing true).tensor (Web.smoothing j))
      antiPerm (.inr false)).trans (by cases j <;> rfl)
  · exact (Web.reglue_next_out ((Web.smoothing true).tensor (Web.smoothing j))
      antiPerm (.inr true)).trans (by cases j <;> rfl)

/-- Arc relabeling from one subdivision of `e4SrcWeb j` to `e4TgtWeb j`. -/
def e4Labels : Option (Unit ⊕ Bool) ≃ Bool ⊕ Bool where
  toFun
    | some (.inl ()) => .inl true
    | some (.inr false) => .inr true
    | none => .inr false
    | some (.inr true) => .inl false
  invFun
    | .inl true => some (.inl ())
    | .inr true => some (.inr false)
    | .inr false => none
    | .inl false => some (.inr true)
  left_inv := by rintro (_ | (⟨⟩ | (_ | _))) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- Subdividing the circle/return arc `.inr true` of `e4SrcWeb j` gives `e4TgtWeb j`. -/
theorem e4_web (j : Bool) :
    ((e4SrcWeb j).subdivide (.inr true)).relabel e4Labels = e4TgtWeb j := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;> cases j
    all_goals simp [e4SrcWeb, e4TgtWeb_next, e4Labels, Web.relabel, Web.subdivide, Web.surgery,
      Web.addCircle, Web.reindex, Web.tensor, Web.smoothing, FoamCat.curlEmb, directEmb,
      swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- Uniform source object of `e4`. -/
def e4SrcObj (j : Bool) : FoamCat P k Bool :=
  ⟨Unit ⊕ Bool, e4SrcWeb j, bif j then 1 else 0⟩

/-- Uniform target object of `e4`. -/
def e4TgtObj (j : Bool) : FoamCat P k Bool :=
  ⟨Bool ⊕ Bool, e4TgtWeb j, bif j then 1 else 0⟩

/-- Actual source vertices of `e4`. -/
theorem e4_src_vertex (j : Bool) :
    ((directContext (P := P) (k := k)).plug negativeCurl).complex.X.X ((), j) =
      e4SrcObj j := by
  cases j <;> rfl

/-- Actual target vertices of `e4`. -/
theorem e4_tgt_vertex (j : Bool) :
    ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.X.X ((), j) =
      e4TgtObj j := by
  cases j <;> rfl

/-- Finite 1-subdivision `WebRecut` for `e4` at resolution `j`. -/
def e4Program (j : Bool) : FoamCat.WebRecut (e4SrcObj (P := P) (k := k) j) (e4TgtObj j) :=
  let X := e4SrcObj (P := P) (k := k) j
  (FoamCat.WebRecut.subdivide X (.inr true)).then
    ((FoamCat.WebRecut.relabel (X.subdivide (.inr true)) e4Labels).then
      (.identify (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
        (⟨Bool ⊕ Bool, W, bif j then 1 else 0⟩ : FoamCat P k Bool)) (e4_web j))))

/-- Wrapped term recut for `e4` at the actual diagram vertices. -/
def e4Term (p : Unit × Bool) : FoamCat.WebRecut
    (((directContext (P := P) (k := k)).plug negativeCurl).complex.X.X p)
    (((antiR2Context (P := P) (k := k)).plug r2Strands).complex.X.X p) :=
  (FoamCat.WebRecut.identify (e4_src_vertex p.2)).then
    ((e4Program p.2).then (FoamCat.WebRecut.identify (e4_tgt_vertex p.2).symm))

/-- State extension computed by `e4`. -/
def extendE4 (σ : Unit ⊕ Bool → Bool) : Bool ⊕ Bool → Bool
  | .inl false => σ (.inr true)
  | .inl true => σ (.inl ())
  | .inr false => σ (.inr true)
  | .inr true => σ (.inr false)

/-- Exact matrix entries of `e4Program`. -/
theorem e4Program_val (j : Bool) (σ : Unit ⊕ Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (e4Program (P := P) (k := k) j).iso.hom.val σ τ =
      Web.chi ((e4SrcWeb j).Adm σ ∧ τ = extendE4 σ) := by
  dsimp [e4Program, FoamCat.WebRecut.iso]
  rw [← Category.assoc, comp_webEq_val _ (e4_web j)]
  change ((e4SrcWeb j).insertMat (.inr true) ⬝
    ((e4SrcWeb j).subdivide (.inr true)).relabelMat e4Labels) σ τ = _
  rw [Web.insertMat_mul_apply]
  simp only [Web.subdivide_adm, Web.relabelMat, Web.extend, Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, e4Labels, extendE4,
    Function.comp_def]
  grind

/-- Admissibility equivalence under `extendE4`. -/
theorem extendE4_adm (j : Bool) (σ : Unit ⊕ Bool → Bool) :
    (e4TgtWeb j).Adm (extendE4 σ) ↔ (e4SrcWeb j).Adm σ := by
  rw [← e4_web j, Web.relabel_adm, Web.subdivide_adm]
  have h : (extendE4 σ ∘ e4Labels) ∘ some = σ := by
    funext x; rcases x with ⟨⟩ | (_ | _) <;> rfl
  rw [h]
  simp [extendE4, e4Labels]

/-- Exact matrix entries of `e4Term` at `false`. -/
theorem e4Term_false_val (σ : Unit ⊕ Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (e4Term (P := P) (k := k) ((), false)).iso.hom.val σ τ =
      Web.chi ((e4SrcWeb false).Adm σ ∧ τ = extendE4 σ) := by
  dsimp [e4Term, FoamCat.WebRecut.iso]
  rw [Category.id_comp, Category.comp_id]
  exact e4Program_val false σ τ

/-- Exact matrix entries of `e4Term` at `true`. -/
theorem e4Term_true_val (σ : Unit ⊕ Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (e4Term (P := P) (k := k) ((), true)).iso.hom.val σ τ =
      Web.chi ((e4SrcWeb true).Adm σ ∧ τ = extendE4 σ) := by
  dsimp [e4Term, FoamCat.WebRecut.iso]
  rw [Category.id_comp, Category.comp_id]
  exact e4Program_val true σ τ

/-- Every colouring is admissible for `e4SrcWeb false` (straight strand + circle). -/
theorem e4SrcWeb_false_adm (s : Unit ⊕ Bool → Bool) : (e4SrcWeb false).Adm s := by
  intro p hp
  rcases p with ⟨⟩ | (_ | _)
  · exact (hp ⟨false, rfl⟩).elim
  · exact (hp ⟨true, rfl⟩).elim
  · rfl

/-- Exact inverse matrix entries of `e4Term` at `false`. -/
theorem e4Term_false_inv_val (τ : Bool ⊕ Bool → Bool) (σ : Unit ⊕ Bool → Bool) :
    (e4Term (P := P) (k := k) ((), false)).iso.inv.val τ σ =
      Web.chi ((e4SrcWeb false).Adm σ ∧ τ = extendE4 σ) := by
  have heq : (e4Term (P := P) (k := k) ((), false)).iso.inv =
      (e4Program (P := P) (k := k) false).iso.inv := by
    dsimp [e4Term, FoamCat.WebRecut.iso]
    erw [Category.comp_id, Category.id_comp]
  have h1 : (e4Term (P := P) (k := k) ((), false)).iso.inv.val =
      ((e4TgtWeb false).proj ⬝ ((((e4SrcWeb false).subdivide (.inr true)).relabelMat
        e4Labels).transpose ⬝ ((e4SrcWeb false).insertMat (.inr true)).transpose)) := by
    rw [heq]
    dsimp [e4Program, FoamCat.WebRecut.iso, FoamCat.relabelIso, FoamCat.subdivisionIso]
    simp only [FoamCat.comp_val, FoamCat.homMk_val]
    rw [webEq_val (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, (0 : ℤ)⟩ : FoamCat P k Bool)) (e4_web false)).symm]
    rw [e4_web false, Matrix.mul_assoc]
    rfl
  rw [h1, Web.proj, Matrix.diagonal_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ ∘ e4Labels)]
  · rw [← e4_web false, Web.relabel_adm]
    simp only [Matrix.transpose_apply, Web.relabelMat, Web.insertMat, Web.eq_extend_iff,
      Web.subdivide_adm, Web.chi_mul_chi, e4SrcWeb_false_adm, true_and]
    apply Web.chi_congr
    simp [funext_iff, Sum.forall, Bool.forall_bool, e4Labels, extendE4, Function.comp_def]
    grind
  · intro x _ hx
    simp [Matrix.transpose_apply, Web.relabelMat, Web.chi, Ne.symm hx]
  · simp

private theorem e4_src_d_false_true :
    ((directContext (P := P) (k := k)).plug negativeCurl).complex.d ((), false) ((), true) =
      (FoamCat.reindex directEmb).map
        (FoamCat.tensor.map (𝟙 (straightWire (P := P) (k := k)))
          ((FoamCat.negCurl (P := P) (k := k)).d false true)) := by
  have hd : ((directContext (P := P) (k := k)).plug negativeCurl).complex.d ((), false) ((), true) =
      (FoamCat.reindex directEmb).map
        (FoamCat.tensor.map ((Cx.single (straightWire (P := P) (k := k)) 0).d () ())
            ((𝟙 (FoamCat.negCurl (P := P) (k := k)).X) false true) +
          FoamCat.tensor.map ((Cx.single (straightWire (P := P) (k := k)) 0).sgn () ())
            ((FoamCat.negCurl (P := P) (k := k)).d false true)) := rfl
  rw [hd]
  have hz : (Cx.single (straightWire (P := P) (k := k)) 0).d () () = 0 := rfl
  have hs : (Cx.single (straightWire (P := P) (k := k)) 0).sgn () () = 𝟙 straightWire := by
    change (0 : ℤ).negOnePow • ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ()) = _
    rw [Mat_.id_apply_self]
    simp only [Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul]
    rfl
  rw [hz, hs, Pairing.map_zero_left, zero_add]

private theorem e4_tgt_d_false_true :
    ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d ((), false) ((), true) =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map (𝟙 (FoamCat.swapArcs (P := P) (k := k)))
          ((twoNeg (P := P) (k := k)).complex.d false true))) := by
  have hd : ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d ((), false) ((), true) =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map ((Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).d () ())
            ((𝟙 (twoNeg (P := P) (k := k)).complex.X) false true) +
          FoamCat.tensor.map ((Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).sgn () ())
            ((twoNeg (P := P) (k := k)).complex.d false true))) := rfl
  rw [hd]
  have hz : (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).d () () = 0 := rfl
  have hs : (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).sgn () () = 𝟙 FoamCat.swapArcs := by
    change (0 : ℤ).negOnePow • ((𝟙 (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).X) () ()) = _
    rw [Mat_.id_apply_self]
    simp only [Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul]
    rfl
  rw [hz, hs, Pairing.map_zero_left, zero_add]

/-- The single nontrivial differential square of `e4` commutes with sign `+1`. -/
theorem e4_edge (p q : Unit × Bool) :
    ((directContext (P := P) (k := k)).plug negativeCurl).complex.d p q ≫
      (e4Term q).iso.hom = (e4Term p).iso.hom ≫
        ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d p q := by
  rcases p with ⟨⟨⟩, i⟩
  rcases q with ⟨⟨⟩, j⟩
  cases i <;> cases j
  · have h1 : ((directContext (P := P) (k := k)).plug negativeCurl).complex.d
        ((), false) ((), false) = 0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
        (((directContext (P := P) (k := k)).plug negativeCurl).complex.d_deg _ _ h)
    have h2 : ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d
        ((), false) ((), false) = 0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
        (((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d_deg _ _ h)
    rw [h1, h2, Limits.zero_comp, Limits.comp_zero]
  · rw [e4_src_d_false_true, e4_tgt_d_false_true]
    apply FoamCat.hom_ext
    rw [FoamCat.comp_val, FoamCat.comp_val]
    change ((e4SrcWeb false).proj ⬝ Web.tmul (straightWire (P := P) (k := k)).web.proj
        ((FoamCat.negCurl (P := P) (k := k)).d false true).val) ⬝
        (e4Term (P := P) (k := k) ((), true)).iso.hom.val =
      (e4Term (P := P) (k := k) ((), false)).iso.hom.val ⬝
        ((e4TgtWeb false).proj ⬝ Web.tmul (FoamCat.swapArcs (P := P) (k := k)).web.proj
          ((FoamCat.twoArcs (P := P) (k := k)).web.saddleMat P false true))
    rw [FoamCat.negCurl_d_val]
    simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
    funext σ τ
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, e4Term_false_val, e4Term_true_val,
      Function.comp_apply]
    by_cases hτ : τ = extendE4 σ
    · subst τ
      rw [extendE4_adm false]
      have hw : (straightWire (P := P) (k := k)).web.Adm (σ ∘ Sum.inl) := fun _ _ => rfl
      have hs : (FoamCat.swapArcs (P := P) (k := k)).web.Adm (extendE4 σ ∘ Sum.inl) :=
        fun p hp => (hp ⟨p, rfl⟩).elim
      have ht : (FoamCat.twoArcs (P := P) (k := k)).web.Adm (extendE4 σ ∘ Sum.inr) := fun _ _ => rfl
      have hsrc_t : (e4SrcWeb true).Adm σ ↔ σ (.inr false) = σ (.inr true) := by
        constructor
        · intro h
          exact h (.inr true) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
        · intro h p hp
          rcases p with ⟨⟩ | (_ | _)
          · exact (hp ⟨false, rfl⟩).elim
          · exact (hp ⟨true, rfl⟩).elim
          · exact h
      simp [hw, hs, ht, e4SrcWeb_false_adm, hsrc_t, FoamCat.curlCircle_adm, extendE4, Web.chi]
      split_ifs <;> grind
    · simp [hτ, Web.chi]
  · have h1 : ((directContext (P := P) (k := k)).plug negativeCurl).complex.d
        ((), true) ((), false) = 0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 1 + 1)
        (((directContext (P := P) (k := k)).plug negativeCurl).complex.d_deg _ _ h)
    have h2 : ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d
        ((), true) ((), false) = 0 :=
      Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 1 + 1)
        (((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d_deg _ _ h)
    rw [h1, h2, Limits.zero_comp, Limits.comp_zero]
  · have h1 : ((directContext (P := P) (k := k)).plug negativeCurl).complex.d
        ((), true) ((), true) = 0 :=
      Classical.byContradiction fun h => (by decide : (1 : ℤ) ≠ 1 + 1)
        (((directContext (P := P) (k := k)).plug negativeCurl).complex.d_deg _ _ h)
    have h2 : ((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d
        ((), true) ((), true) = 0 :=
      Classical.byContradiction fun h => (by decide : (1 : ℤ) ≠ 1 + 1)
        (((antiR2Context (P := P) (k := k)).plug r2Strands).complex.d_deg _ _ h)
    rw [h1, h2, Limits.zero_comp, Limits.comp_zero]

/-- Constructed `CubeRecut` for `e4`. -/
def e4 : CubeRecut
    ((directContext (P := P) (k := k)).plug negativeCurl).complex
    ((antiR2Context (P := P) (k := k)).plug r2Strands).complex where
  vertex := Equiv.refl _
  term := e4Term
  degree := fun ⟨(), j⟩ => by cases j <;> rfl
  edge := e4_edge

/-! ### Recut `e1`: `parallel(parallelBigon)` [shift -1] ≅ `middleR1(negativeStrand)` -/

/-- Arc type of `middleR1Context(negativeStrand)`. -/
abbrev E1TgtArcs := (Bool ⊕ (Bool ⊕ Unit)) ⊕ Bool

/-- Vertex bijection for `e1`: `(p, q) ↦ ((q, ((), ())), p)` swaps the `+` and `-` crossings. -/
def e1Vertex : Bool × Bool ≃ (Bool × (Unit × Unit)) × Bool where
  toFun pq := ((pq.2, ((), ())), pq.1)
  invFun v := (v.2, v.1.1)
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, ⟨(), ()⟩⟩, _⟩ => rfl

/-- Koszul parity bit of `e1`: odd precisely at the circle vertex `(false, true)`. -/
def e1Odd (pq : Bool × Bool) : Bool := !pq.1 && pq.2

/-- Source web of `e1` at `(p, q)`. -/
def e1SrcWeb (p q : Bool) : Web Bool (Bool ⊕ Bool) :=
  (Web.bigonResolution (!p) (!q)).reglue (swap false true)

/-- Two-strand stacking web helper. -/
def stack2Web {E F : Type} (U : Web Bool E) (V : Web Bool F) : Web Bool (E ⊕ F) :=
  ((U.tensor V).reglue (Equiv.sumComm Bool Bool)).reindex stack2Boundary

/-- Middle layer web with a curl or strand on `false` beside a straight wire on `true`. -/
def middleLayerWeb (r : Bool) : Web Bool (Bool ⊕ Unit) :=
  (((Web.smoothing r).reindex FoamCat.curlEmb).tensor
    ⟨1, Function.Embedding.refl Unit⟩).reindex middleEmb

/-- Target web of `e1` at `(p, q)`: `twoNeg(q)`, `middleLayer(curlStrand)`, `twoPos(p)`. -/
def e1TgtWeb (p q : Bool) : Web Bool E1TgtArcs :=
  stack2Web (stack2Web (Web.smoothing q) (middleLayerWeb true)) (Web.smoothing (!p))

/-- Successor table of `e1SrcWeb p q`. -/
theorem e1SrcWeb_next (p q : Bool) (x : Bool ⊕ Bool) :
    (e1SrcWeb p q).next x = match x with
      | .inl false => .inr (!q)
      | .inl true => .inr q
      | .inr false => .inl p
      | .inr true => .inl (!p) := by
  rcases x with ((_ | _) | (_ | _)) <;> cases p <;> cases q
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) false).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) false).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) false).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) false).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_of_notMem _ (swap false true) (by
      simp [Web.bigonResolution_out])).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) true).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) true).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) true).trans (Web.bigonResolution_next _ _ _)
  · exact (Web.reglue_next_out _ (swap false true) true).trans (Web.bigonResolution_next _ _ _)

/-- Successor table of `stack2Web`. -/
theorem stack2Web_next_upper {E F : Type} (U : Web Bool E) (V : Web Bool F) (c : Bool) :
    (stack2Web U V).next (.inl (U.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm Bool Bool) (.inl c)

/-- Lower outgoing cut successor in `stack2Web`. -/
theorem stack2Web_next_lower {E F : Type} (U : Web Bool E) (V : Web Bool F) (c : Bool) :
    (stack2Web U V).next (.inr (V.out c)) = .inl (U.next (U.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm Bool Bool) (.inr c)

/-- Internal upper arc successor in `stack2Web`. -/
theorem stack2Web_next_internal_left {E F : Type} (U : Web Bool E) (V : Web Bool F)
    (x : E) (hx : x ∉ Set.range U.out) :
    (stack2Web U V).next (.inl x) = .inl (U.next x) :=
  Web.reglue_next_of_notMem (U.tensor V) (Equiv.sumComm Bool Bool) (by
    rintro ⟨c | c, hc⟩
    · exact hx ⟨c, Sum.inl_injective hc⟩
    · exact Sum.inr_ne_inl hc)

/-- Successor table of `stack2Web (Web.smoothing q) (middleLayerWeb r)`. -/
theorem stack2Mid_next (q r : Bool) (x : Bool ⊕ (Bool ⊕ Unit)) :
    (stack2Web (Web.smoothing q) (middleLayerWeb r)).next x = match x with
      | .inl false => .inr (.inl r)
      | .inl true => .inr (.inr ())
      | .inr (.inl false) => .inl q
      | .inr (.inl true) => .inr (.inl (!r))
      | .inr (.inr ()) => .inl (!q) := by
  rcases x with (_ | _) | ((_ | _) | ⟨⟩)
  · cases r <;> exact (stack2Web_next_upper (Web.smoothing q) (middleLayerWeb _) false).trans rfl
  · exact (stack2Web_next_upper (Web.smoothing q) (middleLayerWeb r) true).trans rfl
  · cases q <;> exact (stack2Web_next_lower (Web.smoothing _) (middleLayerWeb r) false).trans rfl
  · cases r <;> exact (Web.reglue_next_of_notMem
      ((Web.smoothing q).tensor (middleLayerWeb _)) (Equiv.sumComm Bool Bool) (by
        rintro ⟨((_ | _) | (_ | _)), hc⟩ <;> cases hc)).trans rfl
  · cases q <;> exact (stack2Web_next_lower (Web.smoothing _) (middleLayerWeb r) true).trans rfl

/-- Successor table of `stack2Web (stack2Web (smoothing q) (middleLayerWeb r)) (smoothing (!p))`. -/
theorem middleTripleWeb_next (q r p : Bool) (x : E1TgtArcs) :
    (stack2Web (stack2Web (Web.smoothing q) (middleLayerWeb r)) (Web.smoothing (!p))).next x =
      match x with
      | .inl (.inl false) => .inl (.inr (.inl r))
      | .inl (.inl true) => .inr p
      | .inl (.inr (.inl false)) => .inr (!p)
      | .inl (.inr (.inl true)) => .inl (.inr (.inl (!r)))
      | .inl (.inr (.inr ())) => .inl (.inl (!q))
      | .inr false => .inl (.inl q)
      | .inr true => .inl (.inr (.inr ())) := by
  let U := stack2Web (Web.smoothing q) (middleLayerWeb r)
  let V := Web.smoothing (!p)
  rcases x with (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))
  · exact (stack2Web_next_internal_left U V (.inl false) (by
      rintro ⟨(_ | _), hc⟩ <;> cases hc)).trans (congrArg Sum.inl (stack2Mid_next q r (.inl false)))
  · cases p <;> exact (stack2Web_next_upper U (Web.smoothing _) true).trans rfl
  · cases p <;> exact (stack2Web_next_upper U (Web.smoothing _) false).trans rfl
  · exact (stack2Web_next_internal_left U V (.inr (.inl true)) (by
      rintro ⟨(_ | _), hc⟩ <;> cases hc)).trans
      (congrArg Sum.inl (stack2Mid_next q r (.inr (.inl true))))
  · exact (stack2Web_next_internal_left U V (.inr (.inr ())) (by
      rintro ⟨(_ | _), hc⟩ <;> cases hc)).trans
      (congrArg Sum.inl (stack2Mid_next q r (.inr (.inr ()))))
  · exact (stack2Web_next_lower U V false).trans
      (congrArg Sum.inl (stack2Mid_next q r (.inr (.inl false))))
  · exact (stack2Web_next_lower U V true).trans
      (congrArg Sum.inl (stack2Mid_next q r (.inl true)))

/-- Successor table of `e1TgtWeb p q`. -/
theorem e1TgtWeb_next (p q : Bool) (x : E1TgtArcs) :
    (e1TgtWeb p q).next x = match x with
      | .inl (.inl false) => .inl (.inr (.inl true))
      | .inl (.inl true) => .inr p
      | .inl (.inr (.inl false)) => .inr (!p)
      | .inl (.inr (.inl true)) => .inl (.inr (.inl false))
      | .inl (.inr (.inr ())) => .inl (.inl (!q))
      | .inr false => .inl (.inl q)
      | .inr true => .inl (.inr (.inr ())) :=
  middleTripleWeb_next q true p x

/-- Arc relabeling from three subdivisions of `e1SrcWeb` to `e1TgtWeb`. -/
def e1Labels : Option (Option (Option (Bool ⊕ Bool))) ≃ E1TgtArcs where
  toFun
    | some (some (some (.inl true))) => .inr false
    | none => .inl (.inl false)
    | some none => .inl (.inr (.inl true))
    | some (some (some (.inr false))) => .inl (.inr (.inl false))
    | some (some none) => .inr true
    | some (some (some (.inl false))) => .inl (.inr (.inr ()))
    | some (some (some (.inr true))) => .inl (.inl true)
  invFun
    | .inr false => some (some (some (.inl true)))
    | .inl (.inl false) => none
    | .inl (.inr (.inl true)) => some none
    | .inl (.inr (.inl false)) => some (some (some (.inr false)))
    | .inr true => some (some none)
    | .inl (.inr (.inr ())) => some (some (some (.inl false)))
    | .inl (.inl true) => some (some (some (.inr true)))
  left_inv := by rintro (_ | (_ | (_ | ((_ | _) | (_ | _))))) <;> rfl
  right_inv := by rintro ((((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))) <;> rfl

/-- Three fixed subdivisions turn `e1SrcWeb p q` into `e1TgtWeb p q` for all `(p, q)`. -/
theorem e1_web (p q : Bool) :
    ((((e1SrcWeb p q).subdivide (.inl false)).subdivide
      (some (.inr false))).subdivide none).relabel e1Labels = e1TgtWeb p q := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))) <;> cases p <;> cases q
    all_goals simp [e1SrcWeb_next, e1TgtWeb_next, e1Labels, Web.relabel, Web.subdivide,
      Web.surgery, Web.addCircle, swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- Normalized source object of `e1` with shift `-1`. -/
def e1SrcObj (p q : Bool) : FoamCat P k Bool :=
  ⟨Bool ⊕ Bool, e1SrcWeb p q,
    ((bif p then 0 else -1) + (bif q then 1 else 0)) + (-1)⟩

/-- Normalized target object of `e1` with the matching shift. -/
def e1TgtObj (p q : Bool) : FoamCat P k Bool :=
  ⟨E1TgtArcs, e1TgtWeb p q,
    ((bif q then 1 else 0) + (-1 + 0)) + (bif p then 0 else -1)⟩

/-- Shift arithmetic equality between `e1SrcObj` and `e1TgtObj`. -/
theorem e1_shift_eq (p q : Bool) :
    ((bif p then 0 else -1) + (bif q then 1 else 0)) + (-1 : ℤ) =
      ((bif q then 1 else 0) + (-1 + 0)) + (bif p then 0 else -1) := by
  cases p <;> cases q <;> rfl

/-- Actual source vertex of `e1`. -/
theorem e1_src_vertex (p q : Bool) :
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).X.X (p, q) =
      e1SrcObj p q := by
  change (FoamCat.shiftFunctor P k Bool (-1)).obj
    ((FoamCat.reglue (swap false true)).obj (FoamCat.RII.parallelCx.X.X (p, q))) = _
  rw [FoamCat.parallel_resolution_obj]
  rfl

/-- Actual target vertex of `e1`. -/
theorem e1_tgt_vertex (p q : Bool) :
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X.X
      (e1Vertex (p, q)) = e1TgtObj p q := by
  change ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X.X
    ((q, ((), ())), p) = e1TgtObj p q
  cases p <;> cases q
  all_goals
    simp only [middleR1Context, middleLayerContext, DiagramContext.plug, negativeStrand,
      twoNeg, twoPos, Diagram.complex, Cx.map, Functor.mapMat_, Pairing.tensor, Pairing.matObj,
      FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorObj, FoamCat.negCrossing,
      FoamCat.posCrossing, Cx.twoTerm, Cx.twoTermX, Cx.single, FoamCat.surgery, FoamCat.shiftBy,
      FoamCat.twoArcs, FoamCat.swapArcs, FoamCat.curlStrand, straightWire, e1TgtObj,
      e1TgtWeb, middleLayerWeb, stack2Web, Web.surgery, Web.smoothing, cond, Equiv.swap_mul_self]
    rfl

/-- Finite 3-subdivision `WebRecut` for `e1` at `(p, q)`. -/
def e1Program (p q : Bool) : FoamCat.WebRecut (e1SrcObj (P := P) (k := k) p q) (e1TgtObj p q) :=
  let X := e1SrcObj (P := P) (k := k) p q
  let X1 := X.subdivide (.inl false)
  let X2 := X1.subdivide (some (.inr false))
  let X3 := X2.subdivide none
  (FoamCat.WebRecut.subdivide X (.inl false)).then
    ((FoamCat.WebRecut.subdivide X1 (some (.inr false))).then
      ((FoamCat.WebRecut.subdivide X2 none).then
        ((FoamCat.WebRecut.relabel X3 e1Labels).then
          (.identify (show (X3.relabel e1Labels : FoamCat P k Bool) = e1TgtObj p q by
            dsimp only [X3, X2, X1, X, e1SrcObj, e1TgtObj, FoamCat.subdivide, FoamCat.relabel]
            rw [e1_web p q, e1_shift_eq p q])))))

/-- Signed block isomorphism for `e1` at actual diagram vertices. -/
def e1Block (pq : Bool × Bool) :
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).X.X pq ≅
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X.X (e1Vertex pq) :=
  signIso (e1Odd pq)
    ((eqToIso (e1_src_vertex pq.1 pq.2)).trans
      ((e1Program pq.1 pq.2).iso.trans (eqToIso (e1_tgt_vertex pq.1 pq.2).symm)))

/-- State extension computed by `e1Program`. -/
def extendE1 (σ : Bool ⊕ Bool → Bool) : E1TgtArcs → Bool
  | .inl (.inl false) => σ (.inr false)
  | .inl (.inl true) => σ (.inr true)
  | .inl (.inr (.inl false)) => σ (.inr false)
  | .inl (.inr (.inl true)) => σ (.inr false)
  | .inl (.inr (.inr ())) => σ (.inl false)
  | .inr false => σ (.inl true)
  | .inr true => σ (.inl false)

/-- Admissibility equivalence under `extendE1`. -/
theorem extendE1_adm (p q : Bool) (σ : Bool ⊕ Bool → Bool) :
    (e1TgtWeb p q).Adm (extendE1 σ) ↔ (e1SrcWeb p q).Adm σ := by
  rw [← e1_web p q, Web.relabel_adm, Web.subdivide_adm, Web.subdivide_adm, Web.subdivide_adm]
  have h : (((extendE1 σ ∘ e1Labels) ∘ some) ∘ some) ∘ some = σ := by
    funext x; rcases x with (_ | _) | (_ | _) <;> rfl
  rw [h]
  simp [extendE1, e1Labels]

/-- Exact matrix entries of `e1Program`. -/
theorem e1Program_val (p q : Bool) (σ : Bool ⊕ Bool → Bool) (τ : E1TgtArcs → Bool) :
    (e1Program (P := P) (k := k) p q).iso.hom.val σ τ =
      Web.chi ((e1SrcWeb p q).Adm σ ∧ τ = extendE1 σ) := by
  dsimp [e1Program, FoamCat.WebRecut.iso]
  simp only [← Category.assoc]
  rw [comp_webShiftEq_val (e1_web p q) (e1_shift_eq p q)]
  change ((((e1SrcWeb p q).insertMat (.inl false) ⬝
    ((e1SrcWeb p q).subdivide (.inl false)).insertMat (some (.inr false))) ⬝
    (((e1SrcWeb p q).subdivide (.inl false)).subdivide (some (.inr false))).insertMat none) ⬝
    ((((e1SrcWeb p q).subdivide (.inl false)).subdivide (some (.inr false))).subdivide
      none).relabelMat e1Labels) σ τ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Web.insertMat_mul_apply, Web.insertMat_mul_apply,
    Web.insertMat_mul_apply]
  simp only [Web.subdivide_adm, Web.relabelMat, Web.extend, Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, e1Labels, extendE1,
    Function.comp_def]
  grind

/-- Helper for reading the matrix of a transported `e1` block. -/
theorem e1Block_transport_val (p q : Bool) (σ : Bool ⊕ Bool → Bool) (τ : E1TgtArcs → Bool) :
    (eqToHom (e1_src_vertex (P := P) (k := k) p q).symm ≫
      (e1Block (p, q)).hom ≫ eqToHom (e1_tgt_vertex p q)).val σ τ =
      (parity (e1Odd (p, q)) : R) * Web.chi ((e1SrcWeb p q).Adm σ ∧ τ = extendE1 σ) := by
  have h : eqToHom (e1_src_vertex (P := P) (k := k) p q).symm ≫
      (e1Block (p, q)).hom ≫ eqToHom (e1_tgt_vertex p q) =
      (signIso (e1Odd (p, q)) (e1Program p q).iso).hom := by
    cases hodd : e1Odd (p, q) <;> simp [e1Block, signIso, hodd, Category.assoc]
  rw [h, signIso_hom_val, Matrix.smul_apply, e1Program_val, smul_eq_mul]

/-- Explicit matrix of the transported `e1` source differential. -/
def e1SrcDiffMat (p q p' q' : Bool) : Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R :=
  if p = false ∧ p' = true ∧ q = q' then
    Matrix.diagonal fun σ =>
      Web.chi ((e1SrcWeb p q).Adm σ ∧ σ (.inl false) = σ (.inl true)) * (P.r (σ (.inl false)) : R)
  else if q = false ∧ q' = true ∧ p = p' then
    (parity (!p) : R) • Matrix.diagonal fun σ =>
      Web.chi ((e1SrcWeb p q).Adm σ ∧ σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R)
  else 0

/-- Explicit matrix of the transported `e1` target differential. -/
def e1TgtDiffMat (p q p' q' : Bool) : Matrix (E1TgtArcs → Bool) (E1TgtArcs → Bool) R :=
  if p = false ∧ p' = true ∧ q = q' then
    (parity q : R) • Matrix.diagonal fun τ =>
      Web.chi ((e1TgtWeb p q).Adm τ ∧ τ (.inr false) = τ (.inr true)) * (P.r (τ (.inr false)) : R)
  else if q = false ∧ q' = true ∧ p = p' then
    Matrix.diagonal fun τ =>
      Web.chi ((e1TgtWeb p q).Adm τ ∧ τ (.inl (.inl false)) = τ (.inl (.inl true))) *
        (P.r (τ (.inl (.inl false))) : R)
  else 0

private theorem parallelCx_d_zero (u v : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree v ≠ FoamCat.RII.Parallel.cubeDegree u + 1) :
    (FoamCat.RII.parallelCx (P := P) (k := k)).d u v = 0 :=
  Classical.byContradiction fun hn => h (FoamCat.RII.parallelCx.d_deg u v hn)

private theorem e1_src_d_zero (u v : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree v ≠ FoamCat.RII.Parallel.cubeDegree u + 1) :
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).d u v = 0 := by
  change (FoamCat.shiftFunctor P k Bool (-1)).map
    ((FoamCat.reglue (swap false true)).map
      ((FoamCat.RII.parallelCx (P := P) (k := k)).d u v)) = 0
  rw [parallelCx_d_zero u v h, Functor.map_zero, Functor.map_zero]

private theorem e1_src_d_val (p q p' q' : Bool) :
    (eqToHom (e1_src_vertex (P := P) (k := k) p q).symm ≫
      ((FoamCat.shiftCx (-1)).obj
        ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).d (p, q) (p', q') ≫
      eqToHom (e1_src_vertex p' q')).val = e1SrcDiffMat (P := P) p q p' q' := by
  cases p <;> cases q <;> cases p' <;> cases q'
  all_goals apply transport_hom_val (e1_src_vertex _ _) (e1_src_vertex _ _)
  all_goals intro σ τ
  all_goals simp only [e1SrcDiffMat, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
    and_true, ite_true, ite_false, parity]
  case false.false.false.true =>
    change (FoamCat.RII.edgePA (P := P) (k := k)).val σ τ = _
    rw [FoamCat.RII.edgePA_val, FoamCat.RII.edgeC_val, Matrix.diagonal_transpose,
      Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases h : σ = τ <;> simp [h, e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, Web.chi]
    grind
  case false.false.true.false =>
    change (FoamCat.RII.edgePB (P := P) (k := k)).val σ τ = _
    rw [FoamCat.RII.edgePB_val, FoamCat.RII.edgeD_val, Matrix.diagonal_transpose,
      Matrix.diagonal_apply]
    by_cases h : σ = τ <;> simp [h, e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, Web.chi]
    grind
  case false.true.true.true =>
    change (FoamCat.RII.edgePC (P := P) (k := k)).val σ τ = _
    rw [FoamCat.RII.edgePC_val, FoamCat.RII.edgeA_val, Matrix.diagonal_transpose,
      Matrix.diagonal_apply]
    by_cases h : σ = τ <;> simp [h, e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, Web.chi]
    grind
  case true.false.true.true =>
    change (FoamCat.RII.edgePD (P := P) (k := k)).val σ τ = _
    rw [FoamCat.RII.edgePD_val, FoamCat.RII.edgeB_val, Matrix.transpose_neg, neg_neg,
      Matrix.diagonal_transpose, Matrix.diagonal_apply]
    by_cases h : σ = τ <;> simp [h, e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, Web.chi]
    grind
  all_goals
    rw [e1_src_d_zero _ _ (by dsimp [FoamCat.RII.Parallel.cubeDegree]; decide)]
    simp only [FoamCat.zero_val, Matrix.zero_apply]

private theorem e1_tgt_d_zero (u v : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree v ≠ FoamCat.RII.Parallel.cubeDegree u + 1) :
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
      (e1Vertex u) (e1Vertex v) = 0 := by
  refine Classical.byContradiction fun hn => h ?_
  have hd := ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d_deg
    (e1Vertex u) (e1Vertex v) hn
  rcases u with ⟨(_ | _), (_ | _)⟩ <;> rcases v with ⟨(_ | _), (_ | _)⟩ <;> exact hd

private theorem e1Tgt_adm_iff (p q : Bool) (σ : E1TgtArcs → Bool) :
    (e1TgtWeb p q).Adm σ ↔
      σ (.inl (.inr (.inl true))) = σ (.inl (.inl false)) ∧
      σ (.inr (!p)) = σ (.inl (.inr (.inl false))) ∧
      σ (.inl (.inr (.inl false))) = σ (.inl (.inr (.inl true))) ∧
      σ (.inl (.inl (!q))) = σ (.inl (.inr (.inr ()))) ∧
      σ (.inl (.inr (.inr ()))) = σ (.inr true) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [e1TgtWeb_next] using h (.inl (.inl false)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e1TgtWeb_next] using
        h (.inl (.inr (.inl false))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e1TgtWeb_next] using h (.inl (.inr (.inl true))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e1TgtWeb_next] using h (.inl (.inr (.inr ()))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e1TgtWeb_next] using h (.inr true) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
  · rintro ⟨h1, h2, h3, h4, h5⟩ x hx
    rcases x with (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))
    · simpa [e1TgtWeb_next] using h1
    · exact (hx ⟨true, rfl⟩).elim
    · simpa [e1TgtWeb_next] using h2
    · simpa [e1TgtWeb_next] using h3
    · simpa [e1TgtWeb_next] using h4
    · exact (hx ⟨false, rfl⟩).elim
    · simpa [e1TgtWeb_next] using h5

private theorem stack2Mid_adm_iff (q : Bool) (σ : Bool ⊕ (Bool ⊕ Unit) → Bool) :
    (stack2Web (Web.smoothing q) (middleLayerWeb true)).Adm σ ↔
      σ (.inr (.inl true)) = σ (.inl false) ∧
      σ (.inr (.inl false)) = σ (.inr (.inl true)) ∧
      σ (.inl (!q)) = σ (.inr (.inr ())) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [stack2Mid_next] using h (.inl false) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [stack2Mid_next] using h (.inr (.inl true)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [stack2Mid_next] using h (.inr (.inr ())) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
  · rintro ⟨h1, h2, h3⟩ x hx
    rcases x with (_ | _) | ((_ | _) | ⟨⟩)
    · simpa [stack2Mid_next] using h1
    · exact (hx ⟨true, rfl⟩).elim
    · exact (hx ⟨false, rfl⟩).elim
    · simpa [stack2Mid_next] using h2
    · simpa [stack2Mid_next] using h3

private theorem middleLayer_true_adm (u : Bool ⊕ Unit → Bool) :
    (middleLayerWeb true).Adm u ↔ u (.inl false) = u (.inl true) := by
  constructor
  · intro h
    exact (h (.inl true) (by rintro ⟨(_ | _), hc⟩ <;> cases hc))
  · intro h x hx
    rcases x with (_ | _) | ⟨⟩
    · exact (hx ⟨false, rfl⟩).elim
    · exact h
    · exact (hx ⟨true, rfl⟩).elim

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Plugging into `middleR1Context` is a nested two-strand stack. -/
theorem middleR1_plug_eq (X : Diagram P k Unit) :
    (middleR1Context (P := P) (k := k)).plug X =
      stack2 (stack2 twoNeg (middleLayerContext.plug X)) twoPos := rfl

/-- Zero differential helper for a left-nested triple of stacked two-strand diagrams. -/
theorem stack2_triple_d_zero (U V W : Diagram P k Bool)
    (u u' : U.complex.X.ι) (v v' : V.complex.X.ι) (w w' : W.complex.X.ι)
    (h1 : U.complex.d u u' = 0 ∨ v ≠ v' ∨ w ≠ w')
    (h2 : u ≠ u' ∨ V.complex.d v v' = 0 ∨ w ≠ w')
    (h3 : (u, v) ≠ (u', v') ∨ W.complex.d w w' = 0) :
    (stack2 (stack2 U V) W).complex.d ((u, v), w) ((u', v'), w') = 0 := by
  rw [stack2_d_apply]
  have hright : FoamCat.tensor.map ((stack2 U V).complex.sgn (u, v) (u', v'))
      (W.complex.d w w') = 0 := by
    rcases h3 with h | h
    · have hs : (stack2 U V).complex.sgn (u, v) (u', v') = 0 := by
        change Int.negOnePow _ • ((𝟙 (stack2 U V).complex.X) (u, v) (u', v')) = 0
        erw [Mat_.id_apply_of_ne (stack2 U V).complex.X (u, v) (u', v') h, smul_zero]
      rw [hs, Pairing.map_zero_left]
    · rw [h, Pairing.map_zero_right]
  have hleft : FoamCat.tensor.map ((stack2 U V).complex.d (u, v) (u', v'))
      ((𝟙 W.complex.X) w w') = 0 := by
    by_cases hw : w = w'
    · rw [stack2_d_apply]
      have ha : FoamCat.tensor.map (U.complex.d u u') ((𝟙 V.complex.X) v v') = 0 := by
        rcases h1 with h | h | h
        · rw [h, Pairing.map_zero_left]
        · rw [Mat_.id_apply_of_ne _ v v' h, Pairing.map_zero_right]
        · exact (h hw).elim
      have hb : FoamCat.tensor.map (U.complex.sgn u u') (V.complex.d v v') = 0 := by
        rcases h2 with h | h | h
        · have hs : U.complex.sgn u u' = 0 := by
            change Int.negOnePow _ • ((𝟙 U.complex.X) u u') = 0
            rw [Mat_.id_apply_of_ne _ u u' h, smul_zero]
          rw [hs, Pairing.map_zero_left]
        · rw [h, Pairing.map_zero_right]
        · exact (h hw).elim
      rw [ha, hb, add_zero, Functor.map_zero, Functor.map_zero, Pairing.map_zero_left]
    · rw [Mat_.id_apply_of_ne _ w w' hw, Pairing.map_zero_right]
  rw [hleft, hright, add_zero, Functor.map_zero, Functor.map_zero]

/-- Left-component differential of a left-nested triple stack. -/
theorem stack2_triple_d_left (U V W : Diagram P k Bool)
    (u u' : U.complex.X.ι) (v : V.complex.X.ι) (w : W.complex.X.ι)
    (hV : V.complex.d v v = 0) (hW : W.complex.d w w = 0) :
    (stack2 (stack2 U V) W).complex.d ((u, v), w) ((u', v), w) =
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map
          ((FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
            (FoamCat.tensor.map (U.complex.d u u') (𝟙 (V.complex.X.X v)))))
          (𝟙 (W.complex.X.X w)))) := by
  rw [stack2_d_apply, Mat_.id_apply_self, hW, Pairing.map_zero_right, add_zero,
    stack2_d_apply, Mat_.id_apply_self, hV, Pairing.map_zero_right, add_zero]

/-- Middle-component differential of a left-nested triple stack. -/
theorem stack2_triple_d_mid (U V W : Diagram P k Bool)
    (u : U.complex.X.ι) (v v' : V.complex.X.ι) (w : W.complex.X.ι)
    (hv : v ≠ v') (hW : W.complex.d w w = 0) :
    (stack2 (stack2 U V) W).complex.d ((u, v), w) ((u, v'), w) =
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map
          ((FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
            (FoamCat.tensor.map ((U.complex.deg u).negOnePow • 𝟙 (U.complex.X.X u))
              (V.complex.d v v'))))
          (𝟙 (W.complex.X.X w)))) := by
  rw [stack2_d_apply, Mat_.id_apply_self, hW, Pairing.map_zero_right, add_zero,
    stack2_d_apply, Mat_.id_apply_of_ne _ v v' hv, Pairing.map_zero_right, zero_add]
  change (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
    (FoamCat.tensor.map ((FoamCat.reindex stack2Boundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map ((U.complex.deg u).negOnePow • ((𝟙 U.complex.X) u u)) _))) _)) = _
  rw [Mat_.id_apply_self]

/-- Right-component differential of a left-nested triple stack. -/
theorem stack2_triple_d_right (U V W : Diagram P k Bool)
    (u : U.complex.X.ι) (v : V.complex.X.ι) (w w' : W.complex.X.ι)
    (hw : w ≠ w') :
    (stack2 (stack2 U V) W).complex.d ((u, v), w) ((u, v), w') =
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map (((stack2 U V).complex.deg (u, v)).negOnePow •
            𝟙 ((stack2 U V).complex.X.X (u, v)))
          (W.complex.d w w'))) := by
  rw [stack2_d_apply, Mat_.id_apply_of_ne _ w w' hw, Pairing.map_zero_right, zero_add]
  change (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
    (FoamCat.tensor.map (((stack2 U V).complex.deg (u, v)).negOnePow •
      ((𝟙 (stack2 U V).complex.X) (u, v) (u, v))) _)) = _
  erw [Mat_.id_apply_self]

private theorem e1_tgt_sub_adm (p q : Bool) (σ : E1TgtArcs → Bool) (h : (e1TgtWeb p q).Adm σ) :
    (stack2Web (Web.smoothing q) (middleLayerWeb true)).Adm (σ ∘ Sum.inl) ∧
      (middleLayerWeb true).Adm ((σ ∘ Sum.inl) ∘ Sum.inr) := by
  rw [e1Tgt_adm_iff] at h
  rw [stack2Mid_adm_iff, middleLayer_true_adm]
  exact ⟨⟨h.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.1⟩

private theorem e1_tgt_d_val_p (q : Bool) :
    (eqToHom (e1_tgt_vertex (P := P) (k := k) false q).symm ≫
      ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
        (e1Vertex (false, q)) (e1Vertex (true, q)) ≫
      eqToHom (e1_tgt_vertex true q)).val = e1TgtDiffMat (P := P) false q true q := by
  have hsm (b : Bool) (u : Bool → Bool) : (Web.smoothing b).Adm u := by
    cases b <;> intro x hx <;> exact (hx ⟨x, rfl⟩).elim
  apply transport_hom_val (e1_tgt_vertex false q) (e1_tgt_vertex true q)
  intro σ τ
  simp only [e1TgtDiffMat, and_self, ite_true]
  dsimp only [e1Vertex, Equiv.coe_fn_mk]
  cases q
  · erw [stack2_triple_d_right (P := P) (k := k) twoNeg
      (middleLayerContext.plug negativeStrand) twoPos _ _ _ _ Bool.false_ne_true]
    rw [show (stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeStrand)).complex.deg (false, ((), ())) = 0 from rfl]
    simp only [Int.negOnePow_zero, one_smul, parity, Bool.false_eq_true, ite_false, Int.cast_one]
    change ((e1TgtWeb false false).proj ⬝ Web.tmul
      (stack2Web (Web.smoothing false) (middleLayerWeb true)).proj
      ((Web.smoothing true).saddleMat P false true)) σ τ = _
    simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst τ
      simp only [ite_true, hsm, true_and]
      by_cases ha : (e1TgtWeb false false).Adm σ
      · have hs := (e1_tgt_sub_adm false false σ ha).1
        by_cases he : σ (.inr false) = σ (.inr true)
        · simp [ha, hs, he, Web.chi]
        · simp [ha, hs, he, Web.chi]
      · simp [ha, Web.chi]
    · simp [h]
  · erw [stack2_triple_d_right (P := P) (k := k) twoNeg
      (middleLayerContext.plug negativeStrand) twoPos _ _ _ _ Bool.false_ne_true]
    rw [show (stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeStrand)).complex.deg (true, ((), ())) = 1 from rfl]
    simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
      Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val, Matrix.neg_apply,
      parity, ite_true, Int.cast_neg, neg_one_smul]
    change -((e1TgtWeb false true).proj ⬝ Web.tmul
      (stack2Web (Web.smoothing true) (middleLayerWeb true)).proj
      ((Web.smoothing true).saddleMat P false true)) σ τ = _
    simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst τ
      simp only [ite_true, hsm, true_and]
      by_cases ha : (e1TgtWeb false true).Adm σ
      · have hs := (e1_tgt_sub_adm false true σ ha).1
        by_cases he : σ (.inr false) = σ (.inr true)
        · simp [ha, hs, he, Web.chi]
        · simp [ha, hs, he, Web.chi]
      · simp [ha, Web.chi]
    · simp [h]

private theorem e1_tgt_d_val_q (p : Bool) :
    (eqToHom (e1_tgt_vertex (P := P) (k := k) p false).symm ≫
      ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
        (e1Vertex (p, false)) (e1Vertex (p, true)) ≫
      eqToHom (e1_tgt_vertex p true)).val = e1TgtDiffMat (P := P) p false p true := by
  have hsm (b : Bool) (u : Bool → Bool) : (Web.smoothing b).Adm u := by
    cases b <;> intro x hx <;> exact (hx ⟨x, rfl⟩).elim
  have hms : ((middleLayerContext (P := P) (k := k)).plug negativeStrand).complex.d
      ((), ()) ((), ()) = 0 :=
    Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
      (((middleLayerContext (P := P) (k := k)).plug negativeStrand).complex.d_deg
        ((), ()) ((), ()) h)
  have hsurg : ((Web.smoothing true).surgery false true) = Web.smoothing false := by
    apply Web.ext
    · simp [Web.surgery, Web.smoothing]
    · rfl
  apply transport_hom_val (e1_tgt_vertex p false) (e1_tgt_vertex p true)
  intro σ τ
  have hp : ¬(p = false ∧ p = true ∧ false = true) := by simp
  simp only [e1TgtDiffMat, hp, ite_false, and_self, ite_true]
  dsimp only [e1Vertex, Equiv.coe_fn_mk]
  cases p
  · have hp0 : (twoPos (P := P) (k := k)).complex.d false false = 0 := rfl
    erw [stack2_triple_d_left (P := P) (k := k) twoNeg
      (middleLayerContext.plug negativeStrand) twoPos
      (u := false) (u' := true) (v := ((), ())) (w := false) hms hp0]
    change ((e1TgtWeb false false).proj ⬝ Web.tmul
      ((stack2Web (Web.smoothing false) (middleLayerWeb true)).proj ⬝ Web.tmul
        ((Web.smoothing false).saddleMat P false true) (middleLayerWeb true).proj)
      (Web.smoothing true).proj) σ τ = _
    simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst τ
      simp only [ite_true, hsm, true_and]
      by_cases ha : (e1TgtWeb false false).Adm σ
      · obtain ⟨hs, hm⟩ := e1_tgt_sub_adm false false σ ha
        by_cases he : σ (.inl (.inl false)) = σ (.inl (.inl true))
        · simp [ha, hs, hm, he, Web.chi]
        · simp [ha, hs, hm, he, Web.chi]
      · simp [ha, Web.chi]
    · simp [h]
  · have hp0 : (twoPos (P := P) (k := k)).complex.d true true = 0 := rfl
    erw [stack2_triple_d_left (P := P) (k := k) twoNeg
      (middleLayerContext.plug negativeStrand) twoPos
      (u := false) (u' := true) (v := ((), ())) (w := true) hms hp0]
    change ((stack2Web (stack2Web (Web.smoothing false) (middleLayerWeb true))
        ((Web.smoothing true).surgery false true)).proj ⬝ Web.tmul
      ((stack2Web (Web.smoothing false) (middleLayerWeb true)).proj ⬝ Web.tmul
        ((Web.smoothing false).saddleMat P false true) (middleLayerWeb true).proj)
      ((Web.smoothing true).surgery false true).proj) σ τ = _
    rw [hsurg]
    simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst τ
      simp only [ite_true, hsm, true_and]
      change Web.chi ((e1TgtWeb true false).Adm σ) * _ = _
      by_cases ha : (e1TgtWeb true false).Adm σ
      · obtain ⟨hs, hm⟩ := e1_tgt_sub_adm true false σ ha
        by_cases he : σ (.inl (.inl false)) = σ (.inl (.inl true))
        · simp [ha, hs, hm, he, Web.chi]
        · simp [ha, hs, hm, he, Web.chi]
      · simp [ha, Web.chi]
    · simp [h]

private theorem e1_tgt_d_val (p q p' q' : Bool) :
    (eqToHom (e1_tgt_vertex (P := P) (k := k) p q).symm ≫
      ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
        (e1Vertex (p, q)) (e1Vertex (p', q')) ≫
      eqToHom (e1_tgt_vertex p' q')).val = e1TgtDiffMat (P := P) p q p' q' := by
  by_cases hp : p = false ∧ p' = true ∧ q = q'
  · rcases hp with ⟨rfl, rfl, rfl⟩
    exact e1_tgt_d_val_p q
  · by_cases hq : q = false ∧ q' = true ∧ p = p'
    · rcases hq with ⟨rfl, rfl, rfl⟩
      exact e1_tgt_d_val_q p
    · apply transport_hom_val (e1_tgt_vertex p q) (e1_tgt_vertex p' q')
      intro σ τ
      simp only [e1TgtDiffMat, hp, hq, ite_false]
      have hdeg : FoamCat.RII.Parallel.cubeDegree (p', q') ≠
          FoamCat.RII.Parallel.cubeDegree (p, q) + 1 := by
        cases p <;> cases q <;> cases p' <;> cases q'
        all_goals first | exact (hp ⟨rfl, rfl, rfl⟩).elim | exact (hq ⟨rfl, rfl, rfl⟩).elim |
          (dsimp [FoamCat.RII.Parallel.cubeDegree]; decide)
      rw [e1_tgt_d_zero (p, q) (p', q') hdeg]
      simp only [FoamCat.zero_val, Matrix.zero_apply]

/-- All four differential squares of `e1` commute with Koszul sign `(-1)^(!p && q)`. -/
theorem e1_edge (u v : Bool × Bool) :
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).d u v ≫
      (e1Block v).hom = (e1Block u).hom ≫
        ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
          (e1Vertex u) (e1Vertex v) := by
  rcases u with ⟨p, q⟩
  rcases v with ⟨p', q'⟩
  let dSrc := eqToHom (e1_src_vertex (P := P) (k := k) p q).symm ≫
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex).d (p, q) (p', q') ≫
    eqToHom (e1_src_vertex p' q')
  let dTgt := eqToHom (e1_tgt_vertex (P := P) (k := k) p q).symm ≫
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.d
      (e1Vertex (p, q)) (e1Vertex (p', q')) ≫
    eqToHom (e1_tgt_vertex p' q')
  let bU := eqToHom (e1_src_vertex (P := P) (k := k) p q).symm ≫
    (e1Block (p, q)).hom ≫ eqToHom (e1_tgt_vertex p q)
  let bV := eqToHom (e1_src_vertex (P := P) (k := k) p' q').symm ≫
    (e1Block (p', q')).hom ≫ eqToHom (e1_tgt_vertex p' q')
  have h : dSrc ≫ bV = bU ≫ dTgt := by
    apply FoamCat.hom_ext
    change dSrc.val ⬝ bV.val = bU.val ⬝ dTgt.val
    rw [show dSrc.val = e1SrcDiffMat (P := P) p q p' q' from e1_src_d_val p q p' q',
      show dTgt.val = e1TgtDiffMat (P := P) p q p' q' from e1_tgt_d_val p q p' q']
    have hbU : bU.val = fun s t => (parity (e1Odd (p, q)) : R) *
        Web.chi ((e1SrcWeb p q).Adm s ∧ t = extendE1 s) :=
      funext fun s => funext fun t => e1Block_transport_val p q s t
    have hbV : bV.val = fun s t => (parity (e1Odd (p', q')) : R) *
        Web.chi ((e1SrcWeb p' q').Adm s ∧ t = extendE1 s) :=
      funext fun s => funext fun t => e1Block_transport_val p' q' s t
    rw [hbU, hbV]
    ext σ τ
    by_cases hp : p = false ∧ p' = true ∧ q = q'
    · rcases hp with ⟨rfl, rfl, rfl⟩
      simp only [e1SrcDiffMat, e1TgtDiffMat, and_self, ite_true, Matrix.mul_smul,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hτ : τ = extendE1 σ
      · subst τ
        rw [extendE1_adm]
        have hsign : (parity (e1Odd (true, q)) : R) =
            (parity q : R) * (parity (e1Odd (false, q)) : R) := by
          cases q <;> simp [e1Odd, parity]
        by_cases ha : (e1SrcWeb false q).Adm σ ∧ σ (.inl false) = σ (.inl true)
        · have ht : (e1SrcWeb true q).Adm σ := by
            cases q <;> simp [e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm] at ha ⊢ <;> grind
          have ha' : (e1SrcWeb false q).Adm σ ∧ σ (.inl true) = σ (.inl false) :=
            ⟨ha.1, ha.2.symm⟩
          have hr : (P.r (σ (.inl true)) : R) = (P.r (σ (.inl false)) : R) := by rw [ha.2]
          dsimp only [extendE1]
          rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e1SrcWeb true q).Adm σ ∧
              extendE1 σ = extendE1 σ),
            Web.chi_pos (⟨ha.1, rfl⟩ : (e1SrcWeb false q).Adm σ ∧ extendE1 σ = extendE1 σ),
            Web.chi_pos ha', hr, hsign]
          simp only [one_mul, mul_one, smul_eq_mul]
          ring
        · have hna : ¬((e1SrcWeb false q).Adm σ ∧
              extendE1 σ (.inr false) = extendE1 σ (.inr true)) := by
            simpa [extendE1, eq_comm] using ha
          simp [ha, hna, Web.chi]
      · simp [hτ, Web.chi]
    · by_cases hq : q = false ∧ q' = true ∧ p = p'
      · rcases hq with ⟨rfl, rfl, rfl⟩
        simp only [e1SrcDiffMat, e1TgtDiffMat, hp, ite_false, and_self, ite_true, Matrix.smul_mul,
          Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hτ : τ = extendE1 σ
        · subst τ
          rw [extendE1_adm]
          have hsign : (parity (!p) : R) * (parity (e1Odd (p, true)) : R) =
              (parity (e1Odd (p, false)) : R) := by
            cases p <;> simp [e1Odd, parity]
          by_cases ha : (e1SrcWeb p false).Adm σ ∧ σ (.inr false) = σ (.inr true)
          · have ht : (e1SrcWeb p true).Adm σ := by
              cases p <;> simp [e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm] at ha ⊢ <;> grind
            dsimp only [extendE1]
            rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e1SrcWeb p true).Adm σ ∧
                extendE1 σ = extendE1 σ),
              Web.chi_pos (⟨ha.1, rfl⟩ : (e1SrcWeb p false).Adm σ ∧ extendE1 σ = extendE1 σ)]
            simp only [one_mul, mul_one, smul_eq_mul]
            calc (parity (!p) : R) * ((P.r (σ (.inr false)) : R) *
                  (parity (e1Odd (p, true)) : R))
                = ((parity (!p) : R) * (parity (e1Odd (p, true)) : R)) *
                    (P.r (σ (.inr false)) : R) := by ring
              _ = (parity (e1Odd (p, false)) : R) * (P.r (σ (.inr false)) : R) := by rw [hsign]
          · have hna : ¬((e1SrcWeb p false).Adm σ ∧
                extendE1 σ (.inl (.inl false)) = extendE1 σ (.inl (.inl true))) := by
              simpa [extendE1] using ha
            simp [ha, hna, Web.chi]
        · simp [hτ, Web.chi]
      · simp only [e1SrcDiffMat, e1TgtDiffMat, hp, hq, ite_false, Matrix.zero_mul,
          Matrix.mul_zero, Matrix.zero_apply]
  apply (cancel_epi (eqToIso (e1_src_vertex (P := P) (k := k) p q)).inv).mp
  apply (cancel_mono (eqToIso (e1_tgt_vertex (P := P) (k := k) p' q')).hom).mp
  simpa only [dSrc, dTgt, bU, bV, eqToIso.inv, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h

/-- The signed chain isomorphism `e1` from `parallelContext(parallelBigon)` (shifted by `-1`)
to `middleR1Context(negativeStrand)`. -/
def e1Iso :
    ((FoamCat.shiftCx (-1)).obj
      ((parallelContext (P := P) (k := k)).plug parallelBigon).complex) ≅
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex :=
  Cx.coordinateIso _ _ e1Vertex e1Block
    (fun ⟨p, q⟩ => by cases p <;> cases q <;> rfl)
    e1_edge

end ExoticS4.Gl2.Tangle.MovieTool.MM8Recut
