/- Planar recuts of the MM14 endpoint (Bar-Natan l.1930–1938). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14

/-!
# The cut exchange on the MM14 resolution webs

The two endpoints are presented with a different retained cut. The exposed
arc travels to the other end of the same strip. On the one-component
resolutions this follows the four arcs of that component. On the two middle
resolutions it exchanges the two pairs of arc labels. This determines the
cylinder on each web independently of the R2 contraction.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM14
open CategoryTheory Equiv MovieTool

/-- The cut exchange preserves the vertex and its quantum shift. The two
outer smoothings use a different labelling from the two middle smoothings. -/
def exchangeArcs (s t : Bool) : Perm (Bool ⊕ Bool) :=
  if s = t then swap (.inl false) (.inl true) * sumComm Bool Bool else sumComm Bool Bool

/-- The resolved bigon with the exterior boundary swap and one retained cut. -/
def closedResolution (b s t : Bool) : Web Unit (Bool ⊕ Bool) :=
  ((Web.bigonResolution s t).reglue (swap false true)).reindex (Bent.cut b)

/-- The successor after exchanging the two external incoming ends. -/
def closedNext (s t : Bool) : Bool ⊕ Bool → Bool ⊕ Bool
  | .inl false => .inr t
  | .inl true => .inr (!t)
  | .inr false => .inl (!s)
  | .inr true => .inl s

/-- The exterior permutation leaves the internal successors alone and
interchanges the two successors at the exposed ends. -/
theorem closedResolution_next (b s t : Bool) (a : Bool ⊕ Bool) :
    (closedResolution b s t).next a = closedNext s t a := by
  change ((Web.bigonResolution s t).reglue (swap false true)).next a = _
  rcases a with ((_ | _) | (_ | _))
  · exact (Web.reglue_next_of_notMem _ _ (by
      rintro ⟨c, hc⟩
      cases c <;> simp [Web.bigonResolution_out] at hc)).trans
        (Web.bigonResolution_next s t (.inl false))
  · exact (Web.reglue_next_out (Web.bigonResolution s t) (swap false true) false).trans
      (Web.bigonResolution_next s t (.inr true))
  · exact (Web.reglue_next_of_notMem _ _ (by
      rintro ⟨c, hc⟩
      cases c <;> simp [Web.bigonResolution_out] at hc)).trans
        (Web.bigonResolution_next s t (.inr false))
  · exact (Web.reglue_next_out (Web.bigonResolution s t) (swap false true) true).trans
      (Web.bigonResolution_next s t (.inl true))

/-- The two presentations are related by a relabelling of each entire web,
including every closed component and the labelled retained cut. -/
theorem exchange_web (s t : Bool) :
    (closedResolution false s t).relabel (exchangeArcs s t) = closedResolution true s t := by
  have h (a : Bool ⊕ Bool) : (exchangeArcs s t) (closedNext s t a) =
      closedNext s t (exchangeArcs s t a) := by decide +revert
  refine Web.ext (Equiv.ext fun a => ?_) (Function.Embedding.ext fun () => ?_)
  · simpa only [Web.relabel_next, closedResolution_next, Equiv.apply_symm_apply] using
      h ((exchangeArcs s t).symm a)
  · change exchangeArcs s t (.inl true) = .inr true
    decide +revert


/-- The arc at the retained boundary, before or after the cut exchange. -/
def retainedArc (b : Bool) : Bool ⊕ Bool := bif b then .inr true else .inl true

/-- Admissibility written using the checked successor and retained cut. -/
def ClosedState (b s t : Bool) (σ : Bool ⊕ Bool → Bool) : Prop :=
  ∀ a, a ≠ retainedArc b → σ (closedNext s t a) = σ a

/-- This finite state test is admissibility on the actual closed web. -/
theorem closedState_iff (b s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    (closedResolution b s t).Adm σ ↔ ClosedState b s t σ := by
  have h : (closedResolution b s t).out () = retainedArc b :=
    Web.bigonResolution_out s t b
  simp only [Web.Adm, ClosedState, Set.mem_range, closedResolution_next, h, exists_const,
    eq_comm (a := retainedArc b)]

/-- The two active arcs at the chosen crossing. -/
def activeArc (second a : Bool) : Bool ⊕ Bool := bif second then .inr a else .inl a

/-- The smoothing after one differential edge. -/
def changedState (second s t : Bool) : Bool × Bool :=
  if second then (s, !t) else (!s, t)

/-- The colouring in the other cut presentation. -/
def exchangedColour (s t : Bool) (σ : Bool ⊕ Bool → Bool) : Bool ⊕ Bool → Bool :=
  σ ∘ (exchangeArcs s t).symm

/-- The finite condition for a nonzero saddle entry. -/
def EdgeState (b second s t : Bool) (σ : Bool ⊕ Bool → Bool) : Prop :=
  ClosedState b s t σ ∧ σ (activeArc second false) = σ (activeArc second true)

private instance instDecidableClosedState (b s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    Decidable (ClosedState b s t σ) := inferInstanceAs (Decidable (∀ a : Bool ⊕ Bool,
      a ≠ retainedArc b → σ (closedNext s t a) = σ a))

private instance instDecidableEdgeState (b second s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    Decidable (EdgeState b second s t σ) := inferInstanceAs (Decidable
      (ClosedState b s t σ ∧ σ (activeArc second false) = σ (activeArc second true)))

/-- On a nonzero edge the recut agrees at both vertices and preserves the
pigment at the saddle. The edge exists on one side exactly when it exists
on the other. -/
theorem edgeColourTable (second s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    let p := changedState second s t
    let τ := exchangedColour s t σ
    (EdgeState false second s t σ ↔ EdgeState true second s t τ) ∧
      (EdgeState false second s t σ → ClosedState false p.1 p.2 σ ∧
        exchangedColour p.1 p.2 σ = τ ∧
          τ (activeArc second false) = σ (activeArc second false)) := by
  decide +revert

private theorem exchange_eq (s t : Bool) (σ τ : Bool ⊕ Bool → Bool) :
    τ ∘ exchangeArcs s t = σ ↔ τ = exchangedColour s t σ :=
  ⟨fun h => funext fun a => by
      simpa only [exchangedColour, Function.comp_apply, Equiv.apply_symm_apply] using
        (congrFun h ((exchangeArcs s t).symm a)),
    fun h => funext fun a => by simp [h, exchangedColour]⟩

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The four vertices of either aligned bigon, in the left or right cut presentation. -/
theorem closed_vertex (parallel b i j : Bool) :
    (bigon (P := P) (k := k) parallel b).complex.X.X
      (show (bigon (P := P) (k := k) parallel b).complex.X.ι from by
        cases parallel <;> exact (i, j)) =
      ⟨Bool ⊕ Bool, closedResolution b (if parallel then !i else i)
        (if parallel then !j else j), (bif i then 0 else -1) + (bif j then 1 else 0)⟩ := by
  cases parallel
  · exact congrArg (fun X => (FoamCat.reindex (Bent.cut b)).obj
      ((FoamCat.reglue (swap false true)).obj X)) (FoamCat.antiparallel_resolution_obj i j)
  · exact congrArg (fun X => (FoamCat.reindex (Bent.cut b)).obj
      ((FoamCat.reglue (swap false true)).obj X)) (FoamCat.parallel_resolution_obj i j)

/-- The cylinder on an individual smoothing uses the cut exchange, independent
of the projection and inclusion at the Reidemeister event. -/
def termCylinder (s t : Bool) (q : ℤ) :
    (⟨Bool ⊕ Bool, closedResolution false s t, q⟩ : FoamCat P k Unit) ≅
      (⟨Bool ⊕ Bool, closedResolution true s t, q⟩ : FoamCat P k Unit) :=
  (⟨Bool ⊕ Bool, closedResolution false s t, q⟩ : FoamCat P k Unit).relabelIso
    (exchangeArcs s t) ≪≫ eqToIso (congrArg
      (fun W : Web Unit (Bool ⊕ Bool) => (⟨Bool ⊕ Bool, W, q⟩ : FoamCat P k Unit))
      (exchange_web s t))


open scoped Web in
omit [Invertible (2 : R)] in
/-- The cut exchange intertwines the complete saddle matrix on any of the
four bigon edges, including the circle-bearing states. Any tensor sign
multiplying this edge can be retained on both sides of the equation. -/
theorem closedSaddle_square (second s t : Bool) :
    let p := changedState second s t
    let a := activeArc second false
    let b := activeArc second true
    (closedResolution false s t).saddleMat P a b ⬝
        (closedResolution false p.1 p.2).relabelMat (exchangeArcs p.1 p.2) =
      (closedResolution false s t).relabelMat (exchangeArcs s t) ⬝
        (closedResolution true s t).saddleMat P a b := by
  intro p a b
  ext σ τ
  simp only [Web.saddleMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Web.relabelMat,
    closedState_iff, exchange_eq]
  change Web.chi (EdgeState false second s t σ) * (P.r (σ a) : R) *
        Web.chi (ClosedState false p.1 p.2 σ ∧ τ = exchangedColour p.1 p.2 σ) =
      Web.chi (ClosedState false s t σ ∧ τ = exchangedColour s t σ) *
        (Web.chi (EdgeState true second s t τ) * (P.r (τ a) : R))
  obtain ⟨located, preserves⟩ := edgeColourTable second s t σ
  by_cases hτ : τ = exchangedColour s t σ
  · subst τ
    by_cases h : EdgeState false second s t σ
    · obtain ⟨ht, eqt, hcol⟩ := preserves h
      have hs := h.1
      simp [Web.chi, h, located.mp h, hs, p, a, ht, eqt, hcol]
    · simp [Web.chi, h, mt located.mpr h]
  · by_cases h : EdgeState false second s t σ
    · have eqt := (preserves h).2.1
      have h' : τ ≠ exchangedColour p.1 p.2 σ := fun hc => hτ (hc.trans eqt)
      simp [Web.chi, hτ, h']
    · simp [Web.chi, h, hτ]


/-- A smoothing change is surgery at the two active arc labels. -/
theorem closedResolution_surgery (b second s t : Bool) :
    let p := changedState second s t
    (closedResolution b s t).surgery (activeArc second false) (activeArc second true) =
      closedResolution b p.1 p.2 := by
  intro p
  refine Web.ext (Equiv.ext fun a => ?_) (Function.Embedding.ext fun () => rfl)
  simp only [Web.surgery_next, closedResolution_next]
  decide +revert

private theorem activeArc_ne (second : Bool) : activeArc second false ≠ activeArc second true := by
  cases second <;> decide

/-- The saddle edge in the generated lattice, with its degree-one shift. -/
def closedEdge (cut second s t : Bool) (q : ℤ) :
    let p := changedState second s t
    (⟨Bool ⊕ Bool, closedResolution cut s t, q⟩ : FoamCat P k Unit) ⟶
      (⟨Bool ⊕ Bool, closedResolution cut p.1 p.2, q + 1⟩ : FoamCat P k Unit) :=
  FoamCat.homMk ((closedResolution cut s t).saddleMat P
    (activeArc second false) (activeArc second true)) (by
      change IsFoam P k (closedResolution cut s t) _ (q + 1 - q) _
      rw [← closedResolution_surgery cut second s t, add_sub_cancel_left]
      exact IsFoam.saddle _ _ _ (activeArc_ne second))

private theorem comp_web_eq_val {W V : Web Unit (Bool ⊕ Bool)} {X : FoamCat P k Unit} (q : ℤ)
    (h : W = V) (f : X ⟶ (⟨Bool ⊕ Bool, W, q⟩ : FoamCat P k Unit)) :
    (f ≫ eqToHom (congrArg (fun U => (⟨Bool ⊕ Bool, U, q⟩ : FoamCat P k Unit)) h)).val =
      f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The cylinder's colouring matrix is exactly the relabelling matrix. -/
theorem termCylinder_val (s t : Bool) (q : ℤ) :
    (termCylinder (P := P) (k := k) s t q).hom.val =
      (closedResolution false s t).relabelMat (exchangeArcs s t) :=
  comp_web_eq_val q (exchange_web s t) _

/-- The cut cylinder commutes with the actual lattice saddle at each of the
four cube edges (Bar-Natan l.1930–1938). -/
theorem termCylinder_square (second s t : Bool) (q : ℤ) :
    let p := changedState second s t
    closedEdge (P := P) (k := k) false second s t q ≫ (termCylinder p.1 p.2 (q + 1)).hom =
      (termCylinder s t q).hom ≫ closedEdge true second s t q := by
  intro p
  apply FoamCat.hom_ext
  simpa only [FoamCat.comp_val, termCylinder_val, closedEdge, FoamCat.homMk_val] using
    closedSaddle_square (P := P) second s t

end ExoticS4.Gl2.Tangle.MovieMove.MM14
