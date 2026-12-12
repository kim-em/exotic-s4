/- Explicit recut chain isomorphisms for the grouped MM6 clip (ETW Lemma 4.12; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6StackRecut

/-!
# Recut chain isomorphisms for MM6

Constructs finite `FoamCat.WebRecut` / `MovieTool.CubeRecut` / `MovieTool.Recut` chain
isomorphisms identifying all four presentation cuts in the grouped MM6 clip:

1. Common source `1+ 2- 1- 2-`: uniform-side cut vs mixed-side cut (`sourceRecut`).
2. After uniform R3 (`1+ 1- 2- 1-`): R3 target vs front parallel R2 bigon (`midUniformRecut`).
3. After mixed R3 (`2- 1- 2+ 2-`): R3 target vs back parallel R2 bigon (`midMixedRecut`).
4. Common target `2- 1-`: front and back R2 strand targets vs `survivingPair` (`targetRecut`).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM6

open CategoryTheory Equiv ReidemeisterThree ReidemeisterDiagram
open MovieTool MovieTool.R3Input MovieTool.R3Placement
open Movie.MM6 (tripleExterior survivingPair pairBoundary pairDisk pairExterior
  matching_through pairEquiv pair_insert_remove mixedStep negativeStep negative_blocks)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### 1. Pair-disk recuts: strands and parallel bigon -/

/-- The `pairBoundary` embedding is a bijection between `Fin 3` and `Bool ⊕ Unit`. -/
def pairBoundaryEquiv (front : Bool) : Fin 3 ≃ Bool ⊕ Unit :=
  Equiv.ofBijective (pairBoundary front)
    ⟨(pairBoundary front).injective, by
      intro x
      cases front <;> rcases x with ((_ | _) | ⟨⟩)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩⟩

private theorem pairStrands_out (front : Bool) (i : Fin 3) :
    (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.out i =
      pairBoundaryEquiv front i := by
  cases front <;> fin_cases i <;> rfl

/-- Relabelling `(pairDisk front).plug r2Strands` recovers `strands`. -/
theorem pairStrands_relabel (front : Bool) :
    (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).relabel
      (pairBoundaryEquiv front).symm = strands := by
  change (⟨Fin 3, _, 0 + 0⟩ : FoamCat P k (Fin 3)) = strands
  congr 1
  apply Web.ext
  · apply Equiv.ext
    intro i
    rw [Web.relabel_next]
    change (pairBoundaryEquiv front).symm
      ((((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.next
        (pairBoundaryEquiv front i)) = i
    rw [← pairStrands_out front i, matching_through front i, pairStrands_out front i,
      (pairBoundaryEquiv front).symm_apply_apply]
  · apply Function.Embedding.ext
    intro i
    rw [Web.relabel_out]
    change (pairBoundaryEquiv front).symm
      ((((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.out i) = i
    rw [pairStrands_out front i, (pairBoundaryEquiv front).symm_apply_apply]

/-- Relabelling `CubeRecut` identifying `(pairDisk front).plug r2Strands` with `.flat strands`. -/
def pairStrandsRecut (front : Bool) :
    CubeRecut ((pairDisk (P := P) (k := k) front).plug r2Strands).complex
      (Diagram.flat strands).complex where
  vertex := { toFun := fun _ => (), invFun := fun _ => ((), ()),
              left_inv := fun ⟨(), ()⟩ => rfl, right_inv := fun () => rfl }
  term _ :=
    (FoamCat.WebRecut.relabel _ (pairBoundaryEquiv front).symm).then
      (.identify (pairStrands_relabel front))
  degree _ := rfl
  edge _ _ := by
    have hL : ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.d
        ((), ()) ((), ()) = 0 := by
      change (FoamCat.reindex (pairBoundary front)).map
        (FoamCat.tensor.map ((FoamCat.reglue (swap false true)).map (0 : _ ⟶ _)) _ +
         FoamCat.tensor.map _ (0 : _ ⟶ _)) = 0
      simp only [Functor.map_zero, Pairing.map_zero_left, Pairing.map_zero_right, add_zero]
    have hR : (Diagram.flat (strands (P := P) (k := k))).complex.d () () = 0 := rfl
    change ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.d ((), ()) ((), ()) ≫ _ =
      _ ≫ (Diagram.flat (strands (P := P) (k := k))).complex.d () ()
    rw [hL, hR, Limits.zero_comp, Limits.comp_zero]

/-- Matrix entries of `pairStrandsRecut` at its unique vertex. -/
theorem pairStrandsRecut_val (front : Bool)
    (σ : Bool ⊕ Unit → Bool) (τ : Fin 3 → Bool) :
    ((pairStrandsRecut (P := P) (k := k) front).term ((), ())).iso.hom.val σ τ =
      Web.chi (τ ∘ (pairBoundaryEquiv front).symm = σ) := by
  let X := ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())
  change ((X.relabelIso (pairBoundaryEquiv front).symm).hom ≫
    eqToHom (pairStrands_relabel front)).val σ τ = _
  rw [comp_identify_val (pairStrands_relabel front)]
  have hAdm : X.web.Adm σ := by
    intro p hp
    have hmem : p ∈ Set.range X.web.out :=
      ⟨(pairBoundaryEquiv front).symm p, by
        rw [pairStrands_out front, (pairBoundaryEquiv front).apply_symm_apply]⟩
    exact (hp hmem).elim
  change X.web.relabelMat (pairBoundaryEquiv front).symm σ τ = _
  simp only [Web.relabelMat, hAdm, true_and]
  rfl

/-- Single braid generator at the front (`first`) or back (`second`) bigon site. -/
abbrev siteGen (front positive : Bool) : Diagram P k (Fin 3) :=
  match front with
  | true => first positive
  | false => second positive

/-- Explicit five-arc web of `(pairDisk front).plug parallelBigon` at vertex `(i, j)`. -/
def pairDiskBigonWeb (front i j : Bool) : Web (Fin 3) ((Bool ⊕ Bool) ⊕ Unit) :=
  ((((Web.bigonResolution (!i) (!j)).reglue (swap false true)).tensor
    ⟨1, Function.Embedding.refl Unit⟩).reindex (pairBoundary front))

/-- Explicit six-arc web of `stack (siteGen front true) (siteGen front false)` at `(i, j)`. -/
def stackedBigonWeb (front i j : Bool) : Web (Fin 3) (Fin 3 ⊕ Fin 3) :=
  stackWeb (smoothing front (!i)) (smoothing front j)

/-- Bijection from the subdivided five-arc bigon web to the stacked six-arc bigon web. -/
def pairBigonArcEquiv (front : Bool) : Option ((Bool ⊕ Bool) ⊕ Unit) ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | none => .inr (if front then 1 else 0)
    | some (.inr ()) => .inl (if front then 1 else 0)
    | some (.inl (.inl true)) => .inl (if front then 0 else 1)
    | some (.inl (.inl false)) => .inl 2
    | some (.inl (.inr false)) => .inr (if front then 0 else 1)
    | some (.inl (.inr true)) => .inr 2
  invFun
    | .inl 0 => if front then some (.inl (.inl true)) else some (.inr ())
    | .inl 1 => if front then some (.inr ()) else some (.inl (.inl true))
    | .inl 2 => some (.inl (.inl false))
    | .inr 0 => if front then some (.inl (.inr false)) else none
    | .inr 1 => if front then none else some (.inl (.inr false))
    | .inr 2 => some (.inl (.inr true))
  left_inv := by
    cases front <;> rintro (_ | (((_ | _) | (_ | _)) | ⟨⟩)) <;> rfl
  right_inv := by
    cases front <;> rintro (c | c) <;> fin_cases c <;> rfl

private theorem pairDiskBigonWeb_next (front i j : Bool) (p : (Bool ⊕ Bool) ⊕ Unit) :
    (pairDiskBigonWeb front i j).next p = match p with
      | .inr () => .inr ()
      | .inl (.inl true) => .inl (.inr j)
      | .inl (.inl false) => .inl (.inr (!j))
      | .inl (.inr false) => .inl (.inl i)
      | .inl (.inr true) => .inl (.inl (!i)) := by
  rcases p with (((_ | _) | (_ | _)) | ⟨⟩)
  · have h := Web.reglue_next_of_notMem (Web.bigonResolution (!i) (!j)) (swap false true)
      (p := .inl false) (by rintro ⟨(_ | _), hc⟩ <;> simp [Web.bigonResolution_out] at hc)
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      (.inl false)) = _
    rw [h, Web.bigonResolution_next]
  · have h := Web.reglue_next_out (Web.bigonResolution (!i) (!j)) (swap false true) false
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      ((Web.bigonResolution (!i) (!j)).out false)) = _
    rw [h, Web.bigonResolution_out, Web.bigonResolution_next]
    simp
  · have h := Web.reglue_next_of_notMem (Web.bigonResolution (!i) (!j)) (swap false true)
      (p := .inr false) (by rintro ⟨(_ | _), hc⟩ <;> simp [Web.bigonResolution_out] at hc)
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      (.inr false)) = _
    rw [h, Web.bigonResolution_next]
    simp
  · have h := Web.reglue_next_out (Web.bigonResolution (!i) (!j)) (swap false true) true
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      ((Web.bigonResolution (!i) (!j)).out true)) = _
    rw [h, Web.bigonResolution_out, Web.bigonResolution_next]
    simp
  · rfl

private theorem stackedBigonWeb_next (front i j : Bool) (p : Fin 3 ⊕ Fin 3) :
    (stackedBigonWeb front i j).next p = match p with
      | .inl c => .inr ((smoothing front j).next c)
      | .inr c => .inl ((smoothing front (!i)).next c) := by
  rcases p with c | c
  · exact stackWeb_next_upper (smoothing front (!i)) (smoothing front j) c
  · exact stackWeb_next_lower (smoothing front (!i)) (smoothing front j) c

private theorem pairBigon_web_eq (front i j : Bool) :
    ((pairDiskBigonWeb front i j).subdivide (.inr ())).relabel (pairBigonArcEquiv front) =
      stackedBigonWeb front i j := by
  apply Web.ext
  · apply Equiv.ext
    rintro (c | c) <;> cases front <;> cases i <;> cases j <;> fin_cases c <;>
      simp [Web.relabel, Web.subdivide, Web.surgery, Web.addCircle, pairDiskBigonWeb_next,
        stackedBigonWeb_next, pairBigonArcEquiv, smoothing, swap_apply_def]
  · apply Function.Embedding.ext
    intro c
    cases front <;> fin_cases c <;> rfl

/-- Normalized object for `(pairDisk front).plug parallelBigon` at `(i, j)`. -/
def pairDiskBigonSlot (front i j : Bool) : FoamCat P k (Fin 3) :=
  ⟨(Bool ⊕ Bool) ⊕ Unit, pairDiskBigonWeb front i j,
    (bif i then 0 else -1) + (bif j then 1 else 0)⟩

/-- Normalized object for `stack (siteGen front true) (siteGen front false)` at `(i, j)`. -/
def stackedBigonSlot (front i j : Bool) : FoamCat P k (Fin 3) :=
  ⟨Fin 3 ⊕ Fin 3, stackedBigonWeb front i j,
    (bif i then 0 else -1) + (bif j then 1 else 0)⟩

/-- Vertex object of `(pairDisk front).plug parallelBigon`. -/
theorem pairDiskBigon_obj (front i j : Bool) :
    ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.X ((i, j), ()) =
      pairDiskBigonSlot front i j := by
  change (FoamCat.reindex (pairBoundary front)).obj
    (FoamCat.tensorObj
      ((FoamCat.reglue (swap false true)).obj (FoamCat.RII.parallelCx.X.X (i, j)))
      ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩) = _
  rw [FoamCat.parallel_resolution_obj i j]
  change (⟨(Bool ⊕ Bool) ⊕ Unit, pairDiskBigonWeb front i j,
    (bif i then 0 else -1) + (bif j then 1 else 0) + 0⟩ : FoamCat P k (Fin 3)) = _
  rw [add_zero]; rfl

/-- Vertex bijection for `pairBigonRecut`. -/
def pairBigonVertex (front : Bool) :
    (Bool × Bool) × Unit ≃
      (stack (siteGen (P := P) (k := k) front true) (siteGen front false)).complex.X.ι :=
  match front with
  | true =>
    { toFun := Prod.fst, invFun := fun p => (p, ()),
      left_inv := fun ⟨_, ()⟩ => rfl, right_inv := fun _ => rfl }
  | false =>
    { toFun := Prod.fst, invFun := fun p => (p, ()),
      left_inv := fun ⟨_, ()⟩ => rfl, right_inv := fun _ => rfl }

/-- Vertex object of `stack (siteGen front true) (siteGen front false)`. -/
theorem stackedBigon_obj (front i j : Bool) :
    (stack (siteGen (P := P) (k := k) front true) (siteGen front false)).complex.X.X
        (pairBigonVertex front ((i, j), ())) =
      stackedBigonSlot front i j := by
  cases front <;> cases i <;> cases j
  all_goals
    change (⟨Fin 3 ⊕ Fin 3, _, _⟩ : FoamCat P k (Fin 3)) = stackedBigonSlot _ _ _
    first
    | rfl
    | (congr 1
       change stackWeb ⟨_, _⟩ ⟨_, _⟩ = stackedBigonWeb _ _ _
       simp [stackedBigonWeb, smoothing, firstTurnback, secondTurnback, strands,
         FoamCat.shiftBy, swap_mul_self])

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Subdividing and relabelling `pairDiskBigonSlot` recovers `stackedBigonSlot`. -/
theorem pairBigon_slot_eq (front i j : Bool) :
    ((pairDiskBigonSlot (P := P) (k := k) front i j).subdivide (.inr ())).relabel
      (pairBigonArcEquiv front) = stackedBigonSlot front i j :=
  congrArg (fun W => (⟨Fin 3 ⊕ Fin 3, W,
    (bif i then 0 else -1) + (bif j then 1 else 0)⟩ : FoamCat P k (Fin 3)))
    (pairBigon_web_eq front i j)

/-- Subdivision+relabelling web recut between normalized bigon slots. -/
def pairBigonSlotRecut (front i j : Bool) :
    FoamCat.WebRecut (pairDiskBigonSlot (P := P) (k := k) front i j)
      (stackedBigonSlot front i j) :=
  (FoamCat.WebRecut.subdivide (pairDiskBigonSlot front i j) (.inr ())).then
    ((FoamCat.WebRecut.relabel ((pairDiskBigonSlot front i j).subdivide (.inr ()))
      (pairBigonArcEquiv front)).then
      (.identify (pairBigon_slot_eq front i j)))

/-- Colour extension performed by `pairBigonSlotRecut`. -/
def extendPairBigon (front : Bool) (σ : (Bool ⊕ Bool) ⊕ Unit → Bool) : Fin 3 ⊕ Fin 3 → Bool :=
  Web.extend (σ (.inr ())) σ ∘ (pairBigonArcEquiv front).symm

/-- Matrix entries of `pairBigonSlotRecut`. -/
theorem pairBigonSlotRecut_val (front i j : Bool)
    (σ : (Bool ⊕ Bool) ⊕ Unit → Bool) (τ : Fin 3 ⊕ Fin 3 → Bool) :
    (pairBigonSlotRecut (P := P) (k := k) front i j).iso.hom.val σ τ =
      Web.chi ((pairDiskBigonWeb front i j).Adm σ ∧ τ = extendPairBigon front σ) := by
  let W := pairDiskBigonWeb front i j
  let e := pairBigonArcEquiv front
  have hcomp : (pairBigonSlotRecut (P := P) (k := k) front i j).iso.hom.val =
      W.insertMat (.inr ()) ⬝ (W.subdivide (.inr ())).relabelMat e := by
    simp only [pairBigonSlotRecut, FoamCat.WebRecut.iso_then, Iso.trans_hom, ← Category.assoc]
    erw [comp_identify_val (pairBigon_slot_eq front i j)]
    rfl
  rw [hcomp, Web.insertMat_mul_apply]
  let ξ := Web.extend (σ (.inr ())) σ
  by_cases hA : W.Adm σ
  · have hA₁ : (W.subdivide (.inr ())).Adm ξ := (Web.subdivide_adm W (.inr ()) ξ).mpr ⟨hA, rfl⟩
    have heq : τ ∘ e = ξ ↔ τ = extendPairBigon front σ := by
      constructor
      · intro h; funext x; change τ x = ξ (e.symm x); rw [← h]; simp
      · intro h; funext x; rw [h]; simp only [Function.comp_apply, extendPairBigon, e,
          Equiv.symm_apply_apply]; rfl
    change Web.chi (W.Adm σ) * Web.chi ((W.subdivide (.inr ())).Adm ξ ∧ τ ∘ e = ξ) =
      Web.chi (W.Adm σ ∧ τ = extendPairBigon front σ)
    rw [Web.chi_pos hA, one_mul]
    exact Web.chi_congr (by simp [hA, hA₁, heq])
  · change Web.chi (W.Adm σ) * _ = Web.chi (W.Adm σ ∧ τ = extendPairBigon front σ)
    rw [Web.chi_neg hA, zero_mul, Web.chi_neg (fun h => hA h.1)]

private def pairBigonEdgeSign (p q : Bool × Bool) : ℤ :=
  if p = (false, false) ∧ q = (true, false) then 1
  else if p = (false, false) ∧ q = (false, true) then -1
  else if p = (false, true) ∧ q = (true, true) then 1
  else if p = (true, false) ∧ q = (true, true) then 1
  else 0

private def pairDiskArcs (p q : Bool × Bool) (b : Bool) : (Bool ⊕ Bool) ⊕ Unit :=
  if p.1 != q.1 then .inl (.inl b) else .inl (.inr b)

private def stackedArcs (front : Bool) (p q : Bool × Bool) (b : Bool) : Fin 3 ⊕ Fin 3 :=
  let s : Fin 3 := if front then 0 else 1
  if p.1 != q.1 then .inl (if b then s else 2) else .inr (if b then 2 else s)

private theorem pairDiskBigon_map_transport {X Y : FoamCat P k Bool} (front i₁ i₂ j₁ j₂ : Bool)
    (hX : X = ⟨Bool ⊕ Bool, Web.bigonResolution (!i₁) (!i₂),
      (bif i₁ then 0 else -1) + (bif i₂ then 1 else 0)⟩)
    (hY : Y = ⟨Bool ⊕ Bool, Web.bigonResolution (!j₁) (!j₂),
      (bif j₁ then 0 else -1) + (bif j₂ then 1 else 0)⟩)
    (f : X ⟶ Y)
    (h1 : (FoamCat.reindex (pairBoundary front)).obj
        (FoamCat.tensorObj ((FoamCat.reglue (swap false true)).obj X)
          ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩) =
        pairDiskBigonSlot front i₁ i₂)
    (h2 : (FoamCat.reindex (pairBoundary front)).obj
        (FoamCat.tensorObj ((FoamCat.reglue (swap false true)).obj Y)
          ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩) =
        pairDiskBigonSlot front j₁ j₂)
    (σ τ : (Bool ⊕ Bool) ⊕ Unit → Bool) :
    (eqToHom h1.symm ≫
      (FoamCat.reindex (pairBoundary front)).map
        (FoamCat.tensor.map ((FoamCat.reglue (swap false true)).map f)
          (𝟙 (⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩ : FoamCat P k Unit))) ≫
      eqToHom h2).val σ τ =
    ((pairDiskBigonWeb front i₁ i₂).proj ⬝
      Web.tmul (fun a b => f.val (a ∘ cast (congrArg FoamCat.E hX))
        (b ∘ cast (congrArg FoamCat.E hY)))
        (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj) σ τ := by
  cases hX; cases hY
  have htr : ∀ {A B A' B' : FoamCat P k (Fin 3)} (hA : A = A') (hB : B = B') (φ : A ⟶ B)
      (σ : A'.E → Bool) (τ : B'.E → Bool),
      (eqToHom hA.symm ≫ φ ≫ eqToHom hB).val σ τ =
        φ.val (σ ∘ cast (congrArg FoamCat.E hA)) (τ ∘ cast (congrArg FoamCat.E hB)) := by
    intro _ _ _ _ hA hB φ σ τ; cases hA; cases hB; simp; rfl
  rw [htr h1 h2]
  rfl

private theorem pairDiskBigon_d_edge (front : Bool) (v w : Bool × Bool) :
    ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.d (v, ()) (w, ()) =
      (FoamCat.reindex (pairBoundary front)).map
        (FoamCat.tensor.map
          ((FoamCat.reglue (swap false true)).map (FoamCat.RII.parallelCx.d v w))
          (𝟙 ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩)) := by
  let K := (Cx.map (FoamCat.reglue (P := P) (k := k) (swap false true))).obj FoamCat.RII.parallelCx
  let L : Cx (FoamCat P k Unit) := Cx.single ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩ 0
  have hK : K.d v w = (FoamCat.reglue (swap false true)).map (FoamCat.RII.parallelCx.d v w) := rfl
  have hL : L.d () () = 0 := rfl
  change (FoamCat.reindex (pairBoundary front)).map
    (FoamCat.tensor.map (K.d v w) ((𝟙 L.X) () ()) +
     FoamCat.tensor.map (K.sgn v w) (L.d () ())) = _
  rw [hK, hL, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  rfl

private theorem parallelCx_d_eq_zero (p q : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree q ≠ FoamCat.RII.Parallel.cubeDegree p + 1) :
    (FoamCat.RII.parallelCx (P := P) (k := k)).d p q = 0 :=
  Classical.byContradiction fun hn => h (FoamCat.RII.parallelCx.d_deg p q hn)

private theorem pairDiskBigon_adm_iff (front i j : Bool) (σ : (Bool ⊕ Bool) ⊕ Unit → Bool) :
    (pairDiskBigonWeb front i j).Adm σ ↔
      σ (.inl (.inl false)) = σ (.inl (.inr (!j))) ∧
      σ (.inl (.inr false)) = σ (.inl (.inl i)) := by
  constructor
  · intro h
    have h1 : (.inl (.inl false) : (Bool ⊕ Bool) ⊕ Unit) ∉
        Set.range (pairDiskBigonWeb front i j).out := by
      rintro ⟨c, hc⟩; cases front <;> fin_cases c <;> cases hc
    have h2 : (.inl (.inr false) : (Bool ⊕ Bool) ⊕ Unit) ∉
        Set.range (pairDiskBigonWeb front i j).out := by
      rintro ⟨c, hc⟩; cases front <;> fin_cases c <;> cases hc
    have e1 := h _ h1
    have e2 := h _ h2
    rw [pairDiskBigonWeb_next] at e1 e2
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨h1, h2⟩ p hp
    rcases p with (((_ | _) | (_ | _)) | ⟨⟩)
    · rw [pairDiskBigonWeb_next]; exact h1.symm
    · exfalso; cases front
      · exact hp ⟨1, rfl⟩
      · exact hp ⟨0, rfl⟩
    · rw [pairDiskBigonWeb_next]; exact h2.symm
    · exfalso; cases front <;> exact hp ⟨2, rfl⟩
    · exfalso; cases front
      · exact hp ⟨0, rfl⟩
      · exact hp ⟨1, rfl⟩

private theorem pairDiskBigon_obj' (front i j : Bool) :
    (FoamCat.reindex (pairBoundary front)).obj
      (FoamCat.tensorObj
        ((FoamCat.reglue (swap false true)).obj (FoamCat.RII.parallelCx.X.X (i, j)))
        ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩) =
      pairDiskBigonSlot (P := P) (k := k) front i j :=
  pairDiskBigon_obj front i j

private theorem pairDiskBigon_d_transport (front : Bool) (p q : Bool × Bool) :
    (eqToHom (pairDiskBigon_obj (P := P) (k := k) front p.1 p.2).symm ≫
      ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.d ((p.1, p.2), ())
        ((q.1, q.2), ()) ≫
      eqToHom (pairDiskBigon_obj front q.1 q.2)).val =
    Matrix.diagonal (fun σ : (Bool ⊕ Bool) ⊕ Unit → Bool =>
      (pairBigonEdgeSign p q : R) *
        Web.chi ((pairDiskBigonWeb front p.1 p.2).Adm σ ∧
          σ (pairDiskArcs p q false) = σ (pairDiskArcs p q true)) *
        (P.r (σ (pairDiskArcs p q false)) : R)) := by
  have hU : ∀ (σ : (Bool ⊕ Bool) ⊕ Unit → Bool),
      (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).Adm (σ ∘ Sum.inr) :=
    fun _ _ hp => (hp ⟨(), rfl⟩).elim
  rcases p with ⟨i₁, i₂⟩
  rcases q with ⟨j₁, j₂⟩
  dsimp only
  by_cases hdeg : FoamCat.RII.Parallel.cubeDegree (j₁, j₂) =
      FoamCat.RII.Parallel.cubeDegree (i₁, i₂) + 1
  · cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> try (exact absurd hdeg (by decide))
    · ext σ τ
      rw [pairDiskBigon_d_edge, pairDiskBigon_map_transport front false false false true
        (FoamCat.parallel_resolution_obj false false) (FoamCat.parallel_resolution_obj false true)
        _ (pairDiskBigon_obj' front false false) (pairDiskBigon_obj' front false true)]
      have hf : (fun a b => (FoamCat.RII.parallelCx (P := P) (k := k)).d (false, false)
          (false, true) |>.val
          (a ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj false false)))
          (b ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj false true)))) =
          (FoamCat.RII.edgePA (P := P) (k := k)).val := by
        funext a b; rfl
      rw [hf, FoamCat.RII.edgePA_val, FoamCat.RII.edgeC_val, Matrix.diagonal_transpose,
        Matrix.diagonal_neg]
      simp only [Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hστ : σ = τ
      · subst τ; simp only [Matrix.diagonal_apply_eq]
        by_cases hA : (pairDiskBigonWeb front false false).Adm σ
        · have hA' := (pairDiskBigon_adm_iff front false false σ).mp hA
          have hB : (Web.bigonResolution true true).Adm (σ ∘ Sum.inl) := by
            rw [Web.bigonResolution_adm]; exact ⟨hA'.1.symm, hA'.2.symm⟩
          have heq : σ (.inl (.inr false)) = σ (.inl (.inr true)) := hA'.2.trans hA'.1
          simp [Web.chi, hA, hB, hU σ, heq, pairBigonEdgeSign, pairDiskArcs]
        · simp [Web.chi, hA]
      · simp [Matrix.diagonal_apply_ne _ hστ]
    · ext σ τ
      rw [pairDiskBigon_d_edge, pairDiskBigon_map_transport front false false true false
        (FoamCat.parallel_resolution_obj false false) (FoamCat.parallel_resolution_obj true false)
        _ (pairDiskBigon_obj' front false false) (pairDiskBigon_obj' front true false)]
      have hf : (fun a b => (FoamCat.RII.parallelCx (P := P) (k := k)).d (false, false)
          (true, false) |>.val
          (a ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj false false)))
          (b ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj true false)))) =
          (FoamCat.RII.edgePB (P := P) (k := k)).val := by
        funext a b; rfl
      rw [hf, FoamCat.RII.edgePB_val, FoamCat.RII.edgeD_val, Matrix.diagonal_transpose]
      simp only [Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hστ : σ = τ
      · subst τ; simp only [Matrix.diagonal_apply_eq]
        by_cases hA : (pairDiskBigonWeb front false false).Adm σ
        · have hA' := (pairDiskBigon_adm_iff front false false σ).mp hA
          have hiff : ((Web.bigonResolution false true).Adm (σ ∘ Sum.inl) ∧
              σ (.inl (.inl false)) = σ (.inl (.inl true))) ↔
              σ (.inl (.inl false)) = σ (.inl (.inl true)) := by
            rw [Web.bigonResolution_adm]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨⟨hA'.1.symm, h.symm.trans hA'.2.symm⟩, h⟩
          simp [Web.chi, hA, hiff, hU σ, pairBigonEdgeSign, pairDiskArcs]
        · simp [Web.chi, hA]
      · simp [Matrix.diagonal_apply_ne _ hστ]
    · ext σ τ
      rw [pairDiskBigon_d_edge, pairDiskBigon_map_transport front false true true true
        (FoamCat.parallel_resolution_obj false true) (FoamCat.parallel_resolution_obj true true)
        _ (pairDiskBigon_obj' front false true) (pairDiskBigon_obj' front true true)]
      have hf : (fun a b => (FoamCat.RII.parallelCx (P := P) (k := k)).d (false, true)
          (true, true) |>.val
          (a ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj false true)))
          (b ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj true true)))) =
          (FoamCat.RII.edgePC (P := P) (k := k)).val := by
        funext a b; rfl
      rw [hf, FoamCat.RII.edgePC_val, FoamCat.RII.edgeA_val, Matrix.diagonal_transpose]
      simp only [Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hστ : σ = τ
      · subst τ; simp only [Matrix.diagonal_apply_eq]
        by_cases hA : (pairDiskBigonWeb front false true).Adm σ
        · have hA' := (pairDiskBigon_adm_iff front false true σ).mp hA
          have hiff : (Web.bigonResolution false false).Adm (σ ∘ Sum.inl) ↔
              σ (.inl (.inl false)) = σ (.inl (.inl true)) := by
            rw [Web.bigonResolution_adm]
            constructor
            · intro h; exact h.1.symm.trans h.2.symm
            · intro h; exact ⟨hA'.1.symm, h.symm.trans hA'.1⟩
          simp [Web.chi, hA, hiff, hU σ, pairBigonEdgeSign, pairDiskArcs]
        · simp [Web.chi, hA]
      · simp [Matrix.diagonal_apply_ne _ hστ]
    · ext σ τ
      rw [pairDiskBigon_d_edge, pairDiskBigon_map_transport front true false true true
        (FoamCat.parallel_resolution_obj true false) (FoamCat.parallel_resolution_obj true true)
        _ (pairDiskBigon_obj' front true false) (pairDiskBigon_obj' front true true)]
      have hf : (fun a b => (FoamCat.RII.parallelCx (P := P) (k := k)).d (true, false)
          (true, true) |>.val
          (a ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj true false)))
          (b ∘ cast (congrArg FoamCat.E (FoamCat.parallel_resolution_obj true true)))) =
          (FoamCat.RII.edgePD (P := P) (k := k)).val := by
        funext a b; rfl
      rw [hf, FoamCat.RII.edgePD_val, FoamCat.RII.edgeB_val, Matrix.transpose_neg,
        Matrix.diagonal_transpose, neg_neg]
      simp only [Web.proj, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hστ : σ = τ
      · subst τ; simp only [Matrix.diagonal_apply_eq]
        by_cases hA : (pairDiskBigonWeb front true false).Adm σ
        · have hA' := (pairDiskBigon_adm_iff front true false σ).mp hA
          have hiff : ((Web.bigonResolution false false).Adm (σ ∘ Sum.inl) ∧
              σ (.inl (.inr false)) = σ (.inl (.inr true))) ↔
              σ (.inl (.inr false)) = σ (.inl (.inr true)) := by
            rw [Web.bigonResolution_adm]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨⟨h.trans hA'.1.symm, hA'.2.symm⟩, h⟩
          simp [Web.chi, hA, hiff, hU σ, pairBigonEdgeSign, pairDiskArcs]
        · simp [Web.chi, hA]
      · simp [Matrix.diagonal_apply_ne _ hστ]
  · rw [pairDiskBigon_d_edge, parallelCx_d_eq_zero (i₁, i₂) (j₁, j₂) hdeg,
      Functor.map_zero, Pairing.map_zero_left, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
    have hsign : pairBigonEdgeSign (i₁, i₂) (j₁, j₂) = 0 := by
      cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
        first | rfl | exact absurd (by decide) hdeg
    ext σ τ; simp [hsign]

private theorem stackedBigon_deg (front : Bool) (p : Bool × Bool) :
    (stack (siteGen (P := P) (k := k) front true) (siteGen front false)).complex.deg
      (pairBigonVertex front (p, ())) = FoamCat.RII.Parallel.cubeDegree p := by
  cases front <;> rcases p with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem stackedBigon_d_eq_zero (front : Bool) (p q : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree q ≠ FoamCat.RII.Parallel.cubeDegree p + 1) :
    (stack (siteGen (P := P) (k := k) front true) (siteGen front false)).complex.d
      (pairBigonVertex front (p, ())) (pairBigonVertex front (q, ())) = 0 :=
  Classical.byContradiction fun hn => by
    have hd := (stack (siteGen front true) (siteGen front false)).complex.d_deg _ _ hn
    rw [stackedBigon_deg, stackedBigon_deg] at hd
    exact h hd

private theorem stackedBigon_d_transport (front : Bool) (p q : Bool × Bool) :
    (eqToHom (stackedBigon_obj (P := P) (k := k) front p.1 p.2).symm ≫
      (stack (siteGen (P := P) (k := k) front true) (siteGen front false)).complex.d
        (pairBigonVertex front ((p.1, p.2), ())) (pairBigonVertex front ((q.1, q.2), ())) ≫
      eqToHom (stackedBigon_obj front q.1 q.2)).val =
    Matrix.diagonal (fun σ : Fin 3 ⊕ Fin 3 → Bool =>
      (pairBigonEdgeSign p q : R) *
        Web.chi ((stackedBigonWeb front p.1 p.2).Adm σ ∧
          σ (stackedArcs front p q false) = σ (stackedArcs front p q true)) *
        (P.r (σ (stackedArcs front p q false)) : R)) := by
  have htr : ∀ {X Y X' Y' : FoamCat P k (Fin 3)} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
      (hEX : X.E = X'.E) (hEY : Y.E = Y'.E) (σ : X'.E → Bool) (τ : Y'.E → Bool),
      (eqToHom hX.symm ≫ f ≫ eqToHom hY).val σ τ =
        f.val (fun x => σ (cast hEX x)) (fun x => τ (cast hEY x)) := by
    intro _ _ _ _ hX hY f hEX hEY σ τ; cases hX; cases hY; simp
  have hAdmS : ∀ (a b : Bool) (σ : Fin 3 → Bool), (smoothing a b).Adm σ :=
    fun _ _ _ _ hp => (hp ⟨_, rfl⟩).elim
  rcases p with ⟨i₁, i₂⟩
  rcases q with ⟨j₁, j₂⟩
  dsimp only
  by_cases hdeg : FoamCat.RII.Parallel.cubeDegree (j₁, j₂) =
      FoamCat.RII.Parallel.cubeDegree (i₁, i₂) + 1
  · cases front <;> cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
      try (exact absurd hdeg (by decide))
    all_goals
      ext σ τ
      rw [htr (stackedBigon_obj _ _ _) (stackedBigon_obj _ _ _) _ rfl rfl]
      simp only [pairBigonVertex, Equiv.coe_fn_mk, cast_eq]
      rw [stack_d_apply]
    case' pos.false.false.false.false.true =>
      have h1 : (second (P := P) (k := k) true).complex.d false false = 0 := rfl
      have hs : (second (P := P) (k := k) true).complex.sgn false false = -𝟙 _ := by
        rw [Cx.sgn, Mat_.id_apply_self]
        change ((-1 : ℤ).negOnePow : ℤ) • 𝟙 ((second (P := P) (k := k) true).complex.X.X false) = _
        simp
      rw [h1, hs]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, zero_mul, mul_zero, zero_add]
      change Web.chi ((stackedBigonWeb false false false).Adm σ) *
        ((-(smoothing false true).proj) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing false false).saddleMat P 1 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.false.false.false.true.false =>
      have h2 : (second (P := P) (k := k) false).complex.d false false = 0 := rfl
      have hi : (𝟙 (second (P := P) (k := k) false).complex.X) false false = 𝟙 _ :=
        Mat_.id_apply_self (FoamCat.negCrossing (strands (P := P) (k := k))
          (show (1 : Fin 3) ≠ 2 from by decide)).X false
      rw [h2, hi]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, mul_zero, add_zero]
      change Web.chi ((stackedBigonWeb false false false).Adm σ) *
        (((smoothing false true).saddleMat P 1 2) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          (smoothing false false).proj (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.false.false.true.true.true =>
      have h2 : (second (P := P) (k := k) false).complex.d true true = 0 := rfl
      have hi : (𝟙 (second (P := P) (k := k) false).complex.X) true true = 𝟙 _ :=
        Mat_.id_apply_self (FoamCat.negCrossing (strands (P := P) (k := k))
          (show (1 : Fin 3) ≠ 2 from by decide)).X true
      rw [h2, hi]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, mul_zero, add_zero]
      change Web.chi ((stackedBigonWeb false false true).Adm σ) *
        (((smoothing false true).saddleMat P 1 2) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          (smoothing false true).proj (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.false.true.false.true.true =>
      have h1 : (second (P := P) (k := k) true).complex.d true true = 0 := rfl
      have hs : (second (P := P) (k := k) true).complex.sgn true true = 𝟙 _ := by
        rw [Cx.sgn, Mat_.id_apply_self]
        change ((0 : ℤ).negOnePow : ℤ) • 𝟙 ((second (P := P) (k := k) true).complex.X.X true) = _
        simp
      have hw : ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false := by
        change (⟨swap (1 : Fin 3) 2 * swap (1 : Fin 3) 2,
          Function.Embedding.refl (Fin 3)⟩ : Web (Fin 3) (Fin 3)) = _
        simp [smoothing, swap_mul_self]
      rw [h1, hs]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, zero_mul, mul_zero, zero_add, FoamCat.id_val]
      change Web.chi ((stackWeb ((second (P := P) (k := k) true).complex.X.X true).web
          (smoothing false false)).Adm σ) *
        ((((second (P := P) (k := k) true).complex.X.X true).web.proj) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing false false).saddleMat P 1 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
      rw [hw]
      change Web.chi ((stackedBigonWeb false true false).Adm σ) *
        ((smoothing false false).proj (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing false false).saddleMat P 1 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.true.false.false.false.true =>
      have h1 : (first (P := P) (k := k) true).complex.d false false = 0 := rfl
      have hs : (first (P := P) (k := k) true).complex.sgn false false = -𝟙 _ := by
        rw [Cx.sgn, Mat_.id_apply_self]
        change ((-1 : ℤ).negOnePow : ℤ) • 𝟙 ((first (P := P) (k := k) true).complex.X.X false) = _
        simp
      rw [h1, hs]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, zero_mul, mul_zero, zero_add]
      change Web.chi ((stackedBigonWeb true false false).Adm σ) *
        ((-(smoothing true true).proj) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing true false).saddleMat P 0 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.true.false.false.true.false =>
      have h2 : (first (P := P) (k := k) false).complex.d false false = 0 := rfl
      have hi : (𝟙 (first (P := P) (k := k) false).complex.X) false false = 𝟙 _ :=
        Mat_.id_apply_self (FoamCat.negCrossing (strands (P := P) (k := k))
          (show (0 : Fin 3) ≠ 2 from by decide)).X false
      rw [h2, hi]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, mul_zero, add_zero]
      change Web.chi ((stackedBigonWeb true false false).Adm σ) *
        (((smoothing true true).saddleMat P 0 2) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          (smoothing true false).proj (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.true.false.true.true.true =>
      have h2 : (first (P := P) (k := k) false).complex.d true true = 0 := rfl
      have hi : (𝟙 (first (P := P) (k := k) false).complex.X) true true = 𝟙 _ :=
        Mat_.id_apply_self (FoamCat.negCrossing (strands (P := P) (k := k))
          (show (0 : Fin 3) ≠ 2 from by decide)).X true
      rw [h2, hi]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, mul_zero, add_zero]
      change Web.chi ((stackedBigonWeb true false true).Adm σ) *
        (((smoothing true true).saddleMat P 0 2) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          (smoothing true true).proj (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    case' pos.true.true.false.true.true =>
      have h1 : (first (P := P) (k := k) true).complex.d true true = 0 := rfl
      have hs : (first (P := P) (k := k) true).complex.sgn true true = 𝟙 _ := by
        rw [Cx.sgn, Mat_.id_apply_self]
        change ((0 : ℤ).negOnePow : ℤ) • 𝟙 ((first (P := P) (k := k) true).complex.X.X true) = _
        simp
      have hw : ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false := by
        change (⟨swap (0 : Fin 3) 2 * swap (0 : Fin 3) 2,
          Function.Embedding.refl (Fin 3)⟩ : Web (Fin 3) (Fin 3)) = _
        simp [smoothing, swap_mul_self]
      rw [h1, hs]
      simp only [FoamCat.add_val, Matrix.add_apply, stackHom_val, FoamCat.zero_val,
        Matrix.zero_apply, zero_mul, mul_zero, zero_add, FoamCat.id_val]
      change Web.chi ((stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
          (smoothing true false)).Adm σ) *
        ((((first (P := P) (k := k) true).complex.X.X true).web.proj) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing true false).saddleMat P 0 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
      rw [hw]
      change Web.chi ((stackedBigonWeb true true false).Adm σ) *
        ((smoothing true false).proj (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          ((smoothing true false).saddleMat P 0 2) (σ ∘ Sum.inr) (τ ∘ Sum.inr)) = _
    all_goals
      by_cases hστ : σ = τ
      · subst τ
        simp [Web.proj, Web.saddleMat, hAdmS, pairBigonEdgeSign, stackedArcs, Web.chi, eq_comm]
        split_ifs <;> simp_all
      · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
          by_contra h; push Not at h
          exact hστ (funext fun x => match x with
            | .inl a => congrFun h.1 a | .inr a => congrFun h.2 a)
        rcases hne with h | h <;> simp [Web.proj, Web.saddleMat, Matrix.diagonal_apply_ne _ h,
          Matrix.diagonal_apply_ne _ hστ]
  · rw [stackedBigon_d_eq_zero front (i₁, i₂) (j₁, j₂) hdeg, Limits.zero_comp, Limits.comp_zero]
    have hsign : pairBigonEdgeSign (i₁, i₂) (j₁, j₂) = 0 := by
      cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
        first | rfl | exact absurd (by decide) hdeg
    ext σ τ; simp [hsign]

/-- The finite web recut at each vertex of `(pairDisk front).plug parallelBigon`. -/
def pairBigonTerm (front : Bool) (p : (Bool × Bool) × Unit) :
    FoamCat.WebRecut
      (((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.X p)
      ((stack (siteGen front true) (siteGen front false)).complex.X.X
        (pairBigonVertex front p)) :=
  (FoamCat.WebRecut.identify (pairDiskBigon_obj front p.1.1 p.1.2)).then
    ((pairBigonSlotRecut front p.1.1 p.1.2).then
      (.identify (stackedBigon_obj front p.1.1 p.1.2).symm))

private theorem transport_square {C : Type*} [Category C]
    {A B A' B' C' D' C'' D'' : C}
    (hA : A = A') (hB : B = B') (hC : C' = C'') (hD : D' = D'')
    (d₁ : A ⟶ B) (d₂ : C' ⟶ D') (g₁ : A' ⟶ C'') (g₂ : B' ⟶ D'')
    (h : (eqToHom hA.symm ≫ d₁ ≫ eqToHom hB) ≫ g₂ =
      g₁ ≫ (eqToHom hC.symm ≫ d₂ ≫ eqToHom hD)) :
    d₁ ≫ (eqToHom hB ≫ g₂ ≫ eqToHom hD.symm) =
      (eqToHom hA ≫ g₁ ≫ eqToHom hC.symm) ≫ d₂ := by
  cases hA; cases hB; cases hC; cases hD
  simpa using h

/-- Differential commutation for `pairBigonRecut`. -/
theorem pairBigon_edge (front : Bool) (p q : (Bool × Bool) × Unit) :
    ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.d p q ≫
      (pairBigonTerm front q).iso.hom =
    (pairBigonTerm front p).iso.hom ≫
      (stack (siteGen front true) (siteGen front false)).complex.d
        (pairBigonVertex front p) (pairBigonVertex front q) := by
  rcases p with ⟨⟨i₁, i₂⟩, ⟨⟩⟩
  rcases q with ⟨⟨j₁, j₂⟩, ⟨⟩⟩
  refine transport_square (pairDiskBigon_obj front i₁ i₂) (pairDiskBigon_obj front j₁ j₂)
    (stackedBigon_obj front i₁ i₂) (stackedBigon_obj front j₁ j₂) _ _ _ _ ?_
  dsimp only
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val _ (pairBigonSlotRecut front j₁ j₂).iso.hom,
    FoamCat.comp_val (pairBigonSlotRecut front i₁ i₂).iso.hom,
    pairDiskBigon_d_transport front (i₁, i₂) (j₁, j₂),
    stackedBigon_d_transport front (i₁, i₂) (j₁, j₂)]
  ext σ τ
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, pairBigonSlotRecut_val]
  by_cases hτ : τ = extendPairBigon front σ
  · subst τ
    have hAdm : (stackedBigonWeb front i₁ i₂).Adm (extendPairBigon front σ) ↔
        (pairDiskBigonWeb front i₁ i₂).Adm σ := by
      rw [← pairBigon_web_eq front i₁ i₂, Web.relabel_adm]
      simp [extendPairBigon, Function.comp_def, Web.subdivide_adm, Web.extend]
    have hEq :
        (pairBigonEdgeSign (i₁, i₂) (j₁, j₂) : R) *
          Web.chi ((pairDiskBigonWeb front i₁ i₂).Adm σ ∧
            σ (pairDiskArcs (i₁, i₂) (j₁, j₂) false) =
              σ (pairDiskArcs (i₁, i₂) (j₁, j₂) true)) *
          (P.r (σ (pairDiskArcs (i₁, i₂) (j₁, j₂) false)) : R) =
        (pairBigonEdgeSign (i₁, i₂) (j₁, j₂) : R) *
          Web.chi ((stackedBigonWeb front i₁ i₂).Adm (extendPairBigon front σ) ∧
            extendPairBigon front σ (stackedArcs front (i₁, i₂) (j₁, j₂) false) =
              extendPairBigon front σ (stackedArcs front (i₁, i₂) (j₁, j₂) true)) *
          (P.r (extendPairBigon front σ (stackedArcs front (i₁, i₂) (j₁, j₂) false)) : R) := by
      rw [hAdm]
      cases front <;> cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
        simp [pairBigonEdgeSign, pairDiskArcs, stackedArcs, extendPairBigon,
          pairBigonArcEquiv, Web.extend, eq_comm]
    by_cases hP : (pairDiskBigonWeb front i₁ i₂).Adm σ
    · by_cases hQ : (pairDiskBigonWeb front j₁ j₂).Adm σ
      · simp [Web.chi_pos hP, Web.chi_pos hQ, hEq]
      · have hzero : (pairBigonEdgeSign (i₁, i₂) (j₁, j₂) : R) *
            Web.chi ((pairDiskBigonWeb front i₁ i₂).Adm σ ∧
              σ (pairDiskArcs (i₁, i₂) (j₁, j₂) false) =
                σ (pairDiskArcs (i₁, i₂) (j₁, j₂) true)) *
            (P.r (σ (pairDiskArcs (i₁, i₂) (j₁, j₂) false)) : R) = 0 := by
          by_cases hs : pairBigonEdgeSign (i₁, i₂) (j₁, j₂) = 0
          · simp [hs]
          · have hn : ¬((pairDiskBigonWeb front i₁ i₂).Adm σ ∧
                σ (pairDiskArcs (i₁, i₂) (j₁, j₂) false) =
                  σ (pairDiskArcs (i₁, i₂) (j₁, j₂) true)) := fun h => by
              rw [pairDiskBigon_adm_iff] at hP hQ
              cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
                try exact (hs rfl).elim
              all_goals
                have h2 := h.2
                dsimp only [pairDiskArcs] at h2
                exact hQ (by grind)
            simp [Web.chi_neg hn]
        rw [← hEq]
        simp [Web.chi_pos hP, Web.chi_neg hQ, hzero]
    · simp [hP, Web.chi]
  · simp [Web.chi, hτ]

/-- Subdivision `CubeRecut` identifying `(pairDisk front).plug parallelBigon` with
`stack (siteGen front true) (siteGen front false)`. -/
def pairBigonRecut (front : Bool) :
    CubeRecut ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex
      (stack (siteGen front true) (siteGen front false)).complex where
  vertex := pairBigonVertex front
  term := pairBigonTerm front
  degree := by
    rintro ⟨⟨(_ | _), (_ | _)⟩, ⟨⟩⟩ <;> cases front <;> rfl
  edge := pairBigon_edge front

/-! ### 2. The four assembled MM6 cut recuts -/

/-- One-hole context stacking a diagram on top of a fixed lower diagram. -/
def stackLeftCtx (lower : Diagram P k (Fin 3)) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (sumComm (Fin 3) (Fin 3)) (.left .hole lower))

/-- One-hole context stacking a diagram below a fixed upper diagram. -/
def stackRightCtx (upper : Diagram P k (Fin 3)) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (sumComm (Fin 3) (Fin 3)) (.right upper .hole))

/-- Recut 1: common four-crossing source `1+ 2- 1- 2-`, from the uniform-R3 cut to the
mixed-R3 cut. -/
def sourceRecut :
    Recut
      ((tripleExterior (P := P) (k := k) false).plug (rightSigned false false false))
      ((tripleExterior true).plug (leftSigned true false false)) :=
  (Recut.cube (stackAssocRecut (first true) (stack (second false) (first false))
      (second false))).reverse.then
    (Recut.inContext (stackLeftCtx (second false))
      (Recut.cube (stackAssocRecut (first true) (second false) (first false))).reverse)

/-- Recut 2: after the uniform R3 (`1+ 1- 2- 1-`), from the R3 target cut to the front
parallel R2 bigon cut. -/
def midUniformRecut :
    Recut
      ((tripleExterior (P := P) (k := k) false).plug (leftSigned false false false))
      ((pairExterior true).plug parallelBigon) :=
  (Recut.inContext (stackRightCtx (first true))
    (Recut.cube (stackAssocRecut (first false) (second false) (first false)))).then
    ((Recut.cube (stackAssocRecut (first true) (first false) survivingPair)).reverse.then
      (Recut.inContext (stackLeftCtx survivingPair)
        (Recut.cube (pairBigonRecut true)).reverse))

/-- Recut 3: after the mixed R3 (`2- 1- 2+ 2-`), from the R3 target cut to the back
parallel R2 bigon cut. -/
def midMixedRecut :
    Recut
      ((tripleExterior (P := P) (k := k) true).plug (rightSigned true false false))
      ((pairExterior false).plug parallelBigon) :=
  (Recut.cube (stackAssocRecut survivingPair (second true) (second false))).then
    (Recut.inContext (stackRightCtx survivingPair)
      (Recut.cube (pairBigonRecut false)).reverse)

/-- Recut 4: either parallel R2 strand target identified directly with `survivingPair`. -/
def targetRecut (front : Bool) :
    Recut ((pairExterior (P := P) (k := k) front).plug r2Strands) survivingPair :=
  match front with
  | true =>
      (Recut.inContext (stackLeftCtx survivingPair)
        (Recut.cube (pairStrandsRecut true))).then
        (Recut.cube (stackLeftUnitRecut survivingPair)).reverse
  | false =>
      (Recut.inContext (stackRightCtx survivingPair)
        (Recut.cube (pairStrandsRecut false))).then
        (Recut.cube (stackRightUnitRecut survivingPair)).reverse

/-- Direct chain recut comparing the front and back R2 strand target presentations. -/
def targetBridgeRecut :
    Recut ((pairExterior (P := P) (k := k) true).plug r2Strands)
      ((pairExterior false).plug r2Strands) :=
  (targetRecut true).then (targetRecut false).reverse

end ExoticS4.Gl2.Tangle.MovieMove.MM6
