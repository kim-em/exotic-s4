module

public import ExoticS4.Lib.Annular.MeridionalExteriorFamilies

/-!
# Recutting a family at moving apertures

F 313–324, 354–368. The map from each plotting domain to the physical
movie depends jointly on the parameter and the patch coordinate. All
overlaps are computed in the fiber at that parameter. Recutting changes
the apertures, keeping the entire marked movie, including its Thom path.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open scoped unitInterval Simplicial

variable {P W : Type} [TopologicalSpace P] [TopologicalSpace W]

/-- A finite moving compact cover, in the underlying continuous chart
coordinates of F 313–324, 354–368. The retained exterior is one of the patches. -/
structure MovingCover (P W : Type) [TopologicalSpace P] [TopologicalSpace W] where
  /-- Index of an input or retained exterior patch (F 354–358). -/
  Index : Type
  [finite : Finite Index]
  /-- Parameter-independent domain of the moving plot (F 354–358). -/
  Patch : Index → Type
  [top : ∀ i, TopologicalSpace (Patch i)]
  [compact : ∀ i, CompactSpace (Patch i)]
  /-- Position of a patch point in the physical movie at each parameter (F 354–358). -/
  plot : ∀ i, C(P × Patch i, W)
  covers : ∀ p w, ∃ i u, plot i (p, u) = w

attribute [instance] MovingCover.finite MovingCover.top MovingCover.compact

namespace MovingCover

variable (T : ThomModel) (E : MovingCover P W)

/-- Marked input and exterior families with common values on the moving
overlaps, in all parameters simultaneously (F 313–324). -/
def Marking := {G : ∀ i, LiftedGerm T (P × E.Patch i) //
  ∀ i j p u v, E.plot i (p, u) = E.plot j (p, v) →
    (G i).readingAt (p, u) = (G j).readingAt (p, v)}

/-- Graph of a moving plot over the parameter space (F 354–368). -/
def track (i : E.Index) : C(P × E.Patch i, P × W) :=
  ContinuousMap.fst.prodMk (E.plot i)

theorem track_cover (w : P × W) : ∃ i u, E.track i u = w :=
  let ⟨i, u, hu⟩ := E.covers w.1 w.2
  ⟨i, (w.1, u), Prod.ext rfl hu⟩

/-- Restriction is an equivalence even when patch images move relative to
the ambient movie (F 354–368). Its inverse physically sews the marked data. -/
def cut [CompactSpace P] [T2Space P] [T2Space W] :
    LiftedGerm T (P × W) ≃ E.Marking T :=
  let paste (G : E.Marking T) := LiftedGerm.existsUnique_sew E.track
    (quotient_of_finite_cover E.track E.track_cover) G.val
    (fun i j u v h => (congrArg (fun p => (G.val i).readingAt (p, u.2))
      (congrArg Prod.fst h)).trans (G.property i j v.1 _ _
        ((congrArg (fun p => E.plot i (p, u.2)) (congrArg Prod.fst h)).symm.trans
          (congrArg Prod.snd h))))
  { toFun G := ⟨fun i => G.pullback (E.track i), fun _ _ p _ _ h =>
      congrArg (fun w => G.readingAt (p, w)) h⟩
    invFun G := (paste G).exists.choose
    left_inv _ := (paste _).unique (paste _).exists.choose_spec (fun _ => rfl)
    right_inv G := Subtype.ext (funext (paste G).exists.choose_spec) }

variable {Q : Type} [TopologicalSpace Q] (u : C(Q, P))

/-- Restrict both the motion of the apertures and their marked data along
the same parameter map (F 313–324, 354–368). -/
def baseChange : MovingCover Q W where
  Index := E.Index
  Patch := E.Patch
  plot i := (E.plot i).comp (u.prodMap (ContinuousMap.id _))
  covers q := E.covers (u q)

/-- Pull back all marked germs along a change of parameter (F 313–324, 354–368). -/
def restrictMarking (m : E.Marking T) : (E.baseChange u).Marking T :=
  ⟨fun i => reparametrize T u (m.val i), fun i j q a b h => m.property i j (u q) a b h⟩

variable [CompactSpace P] [T2Space P] [T2Space W] [CompactSpace Q] [T2Space Q]

/-- Pullback commutes with the unique sewing, in particular on every face
and degeneracy of any simplex of apertures (F 313–324, 354–368). -/
theorem sew_restrict (m : E.Marking T) :
    ((E.baseChange u).cut T).symm (E.restrictMarking T u m) =
      reparametrize T u ((E.cut T).symm m) :=
  ((E.baseChange u).cut T).symm_apply_eq.mpr
    ((congrArg (E.restrictMarking T u) ((E.cut T).apply_symm_apply m)).symm.trans
      (Subtype.ext (funext fun _ => LiftedGerm.ext_reading fun _ => rfl)))

/-- Changing from one family of charts to another on the same physical
movie, allowing different patch domains and index types (F 354–368). -/
def recut (E' : MovingCover P W) : E.Marking T ≃ E'.Marking T :=
  (E.cut T).symm.trans (E'.cut T)

/-- The chart cocycle holds on the full lift and all moving carriers (F 354–368). -/
theorem recut_trans (E' E'' : MovingCover P W) (m : E.Marking T) :
    E'.recut T E'' (E.recut T E' m) = E.recut T E'' m :=
  congrArg (E''.cut T) ((E'.cut T).symm_apply_apply _)

/-- Face restrictions of a recut agree with recutting the restricted
apertures, including all higher parameter simplices (F 354–368). -/
theorem recut_restrict (E' : MovingCover P W) (m : E.Marking T) :
    (E.baseChange u).recut T (E'.baseChange u) (E.restrictMarking T u m) =
      E'.restrictMarking T u (E.recut T E' m) :=
  (congrArg ((E'.baseChange u).cut T) (E.sew_restrict T u m)).trans
    (Subtype.ext (funext fun _ => LiftedGerm.ext_reading fun _ => rfl))

open CategoryTheory

/-- The simplicial change of aperture family. A further simplex parameter
can vary independently of the parameters that move the cover (F 354–368). -/
def chartIso (E' : MovingCover P W) : patchFamilies T E.track ≅ patchFamilies T E'.track :=
  familySewing T E.track E.track_cover ≪≫ (familySewing T E'.track E'.track_cover).symm

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- Recut the exterior family while changing its coefficient complex by the
given disk chain map. Each output simplex lives in its new physical patches
with the target foam differential (F 354–368). -/
def chartAction (E' : MovingCover P W) (f : GComplex.Hom A B) (q : ℤ) :
    (patchFamilies T E.track).chainComplex (A.quantumCochains q) ⟶
      (patchFamilies T E'.track).chainComplex (B.quantumCochains q) :=
  SSet.chainComplexMap (E.chartIso T E').hom _ ≫
    ((SSet.chainComplexFunctor _).map (f.quantumCochains q)).app _

/-- The generator formula for any nonclosed foam coefficient. In particular
one can use the normalized signed movie with its actual quantum shift
as the coefficient map (F 354–368, 578–586). -/
theorem chartAction_simplex (E' : MovingCover P W) (f : GComplex.Hom A B) (q : ℤ)
    {n : ℕ} (s : (patchFamilies T E.track) _⦋n⦌) :
    (patchFamilies T E.track).ιChainComplex s ≫ (E.chartAction T E' f q).f n =
      f.quantumCochains q ≫
        (patchFamilies T E'.track).ιChainComplex ((E.chartIso T E').hom.app _ s) :=
  (SSet.ι_chainComplexMap_f_assoc _ _ _ _ s
    (Limits.Sigma.map (fun _ => f.quantumCochains q))).trans (Limits.Sigma.ι_map _ _)

end MovingCover

/-- Rotate both meridional input blocks and their entire retained exterior
by a parameter-dependent longitude. Covers all six movie patches and permits
arbitrary changes of the two longitude cuts (F 354–368, 427–435). -/
def rotatingMovieCover (r : I) (angle : C(P, Circle)) : MovingCover P (I × SolidTorus) where
  Index := Bool × Option Bool
  Patch i := I × AperturePatch r i.2
  plot i := ⟨fun z =>
    let w := moviePatch r i z.2
    (w.1, angle z.1 * w.2.1, w.2.2),
    (by fun_prop)⟩
  covers p w :=
    let ⟨i,u,hu⟩ := movie_cover r (w.1, (angle p)⁻¹ * w.2.1, w.2.2)
    ⟨i, u, (congrArg (fun v : I × SolidTorus => (v.1, angle p * v.2.1, v.2.2)) hu).trans
      (Prod.ext rfl (Prod.ext (mul_inv_cancel_left _ _) rfl))⟩

end ExoticS4.Annular.MeridionalCut
