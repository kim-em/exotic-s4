module

public import ExoticS4.Lib.Strict.TraceMap

/-!
# Normalized adjunctions on enriched Hom kernels

The normalized disk bends of F l.812–826 and 1515–1545 use units and counits
of bidegree `(0, 0)`. A strictly natural choice of these maps with triangle
identities gives inverse chain maps on the entire Hom kernels. Naturality
in both exterior arguments then gives the comparison on derived bars,
including the length-zero marking (F l.745–760 and 843–852).
-/

public noncomputable section

namespace ExoticS4.Strict

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Strict enriched adjunction data after normalizing the bend shifts
in F l.1515–1528. The naturality equations apply to every Hom chain. -/
structure NormalizedAdjunction (F : DGFunctor C D) (G : DGFunctor D C) where
  /-- The marked unit at a free input on the source side. -/
  unit : ∀ x, (C.Hom x (G.obj (F.obj x))).V
  unit_deg : ∀ x, unit x ∈ (C.Hom x (G.obj (F.obj x))).deg 0 0
  unit_closed : ∀ x, (C.Hom x (G.obj (F.obj x))).d (unit x) = 0
  unit_natural : ∀ x x' (f : (C.Hom x x').V),
    C.compL x x' (G.obj (F.obj x')) (unit x') f =
      C.compL x (G.obj (F.obj x)) (G.obj (F.obj x'))
        ((G.map (F.obj x) (F.obj x')).f ((F.map x x').f f)) (unit x)
  /-- The marked counit at a free input on the target side. -/
  counit : ∀ y, (D.Hom (F.obj (G.obj y)) y).V
  counit_deg : ∀ y, counit y ∈ (D.Hom (F.obj (G.obj y)) y).deg 0 0
  counit_closed : ∀ y, (D.Hom (F.obj (G.obj y)) y).d (counit y) = 0
  counit_natural : ∀ y y' (g : (D.Hom y y').V),
    D.compL (F.obj (G.obj y)) y y' g (counit y) =
      D.compL (F.obj (G.obj y)) (F.obj (G.obj y')) y' (counit y')
        ((F.map (G.obj y) (G.obj y')).f ((G.map y y').f g))
  left_triangle : ∀ x,
    D.compL (F.obj x) (F.obj (G.obj (F.obj x))) (F.obj x) (counit (F.obj x))
      ((F.map x (G.obj (F.obj x))).f (unit x)) = D.id (F.obj x)
  right_triangle : ∀ y,
    C.compL (G.obj y) (G.obj (F.obj (G.obj y))) (G.obj y)
      ((G.map (F.obj (G.obj y)) y).f (counit y)) (unit (G.obj y)) = C.id (G.obj y)

namespace NormalizedAdjunction

variable {F : DGFunctor C D} {G : DGFunctor D C} (A : NormalizedAdjunction F G)

private def precompose (E : DGCat k) {a b : E.Obj} (c : E.Obj)
    (u : (E.Hom a b).V) (hu : u ∈ (E.Hom a b).deg 0 0) (hdu : (E.Hom a b).d u = 0) :
    GComplex.Hom (E.Hom b c) (E.Hom a c) where
  f := (E.compL a b c).flip u
  comm := LinearMap.ext fun f => by
    change E.compL a b c ((E.Hom b c).d f) u = (E.Hom a c).d (E.compL a b c f u)
    rw [E.d_compL, hdu, map_zero, add_zero]
  deg_le h q _ hf := E.compL_mem a b c hf hu (add_zero h) (add_zero q)

private def postcompose (E : DGCat k) (a : E.Obj) {b c : E.Obj}
    (u : (E.Hom b c).V) (hu : u ∈ (E.Hom b c).deg 0 0) (hdu : (E.Hom b c).d u = 0) :
    GComplex.Hom (E.Hom a b) (E.Hom a c) where
  f := E.compL a b c u
  comm := LinearMap.ext fun f => by
    change E.compL a b c u ((E.Hom a b).d f) = (E.Hom a c).d (E.compL a b c u f)
    rw [E.d_compL, hdu, map_zero, LinearMap.zero_apply, zero_add, (E.Hom b c).sgn_deg 0 0 _ hu]
    simp
  deg_le h q _ hf := E.compL_mem a b c hu hf (zero_add h) (zero_add q)

private theorem map_compL (H : DGFunctor C D) (a b c : C.Obj) (g : (C.Hom b c).V)
    (f : (C.Hom a b).V) :
    (H.map a c).f (C.compL a b c g f) =
      D.compL (H.obj a) (H.obj b) (H.obj c) ((H.map b c).f g) ((H.map a b).f f) :=
  H.map_comp a b c f g

/-- The mate on the whole enriched Hom complex, `f ↦ G(f) ∘ η`
(F l.812–826). -/
def mate (x : C.Obj) (y : D.Obj) : GComplex.Hom (D.Hom (F.obj x) y) (C.Hom x (G.obj y)) :=
  (precompose C (G.obj y) (A.unit x) (A.unit_deg x) (A.unit_closed x)).comp (G.map (F.obj x) y)

/-- The inverse mate on the whole enriched Hom complex, `g ↦ ε ∘ F(g)`
(F l.817–826 and 1520–1528). -/
def unmate (x : C.Obj) (y : D.Obj) : GComplex.Hom (C.Hom x (G.obj y)) (D.Hom (F.obj x) y) :=
  (postcompose D (F.obj x) (A.counit y) (A.counit_deg y) (A.counit_closed y)).comp
    (F.map x (G.obj y))

@[simp] theorem mate_apply (x : C.Obj) (y : D.Obj) (f : (D.Hom (F.obj x) y).V) :
    (A.mate x y).f f = C.compL x (G.obj (F.obj x)) (G.obj y)
      ((G.map (F.obj x) y).f f) (A.unit x) := by
  unfold mate precompose
  rfl

@[simp] theorem unmate_apply (x : C.Obj) (y : D.Obj) (g : (C.Hom x (G.obj y)).V) :
    (A.unmate x y).f g = D.compL (F.obj x) (F.obj (G.obj y)) y
      (A.counit y) ((F.map x (G.obj y)).f g) := by
  unfold unmate postcompose
  rfl

/-- Inserting the identity at the bent input reads the marked unit
on the free disk argument (F l.819–826). -/
theorem mate_id (x : C.Obj) : (A.mate x (F.obj x)).f (D.id (F.obj x)) = A.unit x := by
  rw [mate_apply, G.map_id, C.id_compL]

/-- Turning and straightening the same bend cancels on every chain of
the facing Hom, including nonzero homological degrees (F l.814–826). -/
theorem unmate_mate (x : C.Obj) (y : D.Obj) (f : (D.Hom (F.obj x) y).V) :
    (A.unmate x y).f ((A.mate x y).f f) = f := by
  rw [unmate_apply, mate_apply, map_compL, ← D.compL_assoc, ← A.counit_natural, D.compL_assoc,
    A.left_triangle, D.compL_id]

/-- The triangle in the other direction for a free disk input
(F l.814–826). -/
theorem mate_unmate (x : C.Obj) (y : D.Obj) (g : (C.Hom x (G.obj y)).V) :
    (A.mate x y).f ((A.unmate x y).f g) = g := by
  rw [mate_apply, unmate_apply, map_compL, C.compL_assoc, ← A.unit_natural, ← C.compL_assoc,
    A.right_triangle, C.id_compL]

/-- The mate is a map of full Hom kernels, intertwining the exterior
arrow on either side before the coend is formed (F l.749–760 and 843–852). -/
def mateKernel : Bimodule.Hom (Bimodule.ofFunctor F) ((Bimodule.diagonal C).restrictTarget G) where
  app := A.mate
  natural_right a b y g f := by
    change (D.Hom (F.obj b) y).V at g
    change (A.mate a y).f (D.compL (F.obj a) (F.obj b) y g ((F.map a b).f f)) =
      C.compL a b (G.obj y) ((A.mate b y).f g) f
    rw [mate_apply, mate_apply, map_compL, C.compL_assoc, ← A.unit_natural, ← C.compL_assoc]
  natural_left x y y' g f := by
    change (D.Hom (F.obj x) y).V at f
    change (A.mate x y').f (D.compL (F.obj x) y y' g f) =
      C.compL x (G.obj y) (G.obj y') ((G.map y y').f g) ((A.mate x y).f f)
    rw [mate_apply, mate_apply, map_compL, C.compL_assoc]

/-- Straightening the normalized bend is natural for both exterior actions
on the full Hom kernel (F l.812–826 and 843–852). -/
def unmateKernel :
    Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G) (Bimodule.ofFunctor F) where
  app := A.unmate
  natural_right a b y g f := by
    change (C.Hom b (G.obj y)).V at g
    change (A.unmate a y).f (C.compL a b (G.obj y) g f) =
      D.compL (F.obj a) (F.obj b) y ((A.unmate b y).f g) ((F.map a b).f f)
    rw [unmate_apply, unmate_apply, map_compL, D.compL_assoc]
  natural_left x y y' g f := by
    change (C.Hom x (G.obj y)).V at f
    change (A.unmate x y').f (C.compL x (G.obj y) (G.obj y') ((G.map y y').f g) f) =
      D.compL (F.obj x) y y' g ((A.unmate x y).f f)
    rw [unmate_apply, unmate_apply, map_compL, ← D.compL_assoc, ← A.counit_natural, D.compL_assoc]

/-- Evaluate the mate kernel at its two specified endpoints (F l.817–826). -/
theorem mateKernel_app (x : C.Obj) (y : D.Obj) :
    A.mateKernel.app x y = A.mate x y := by
  unfold mateKernel
  rfl

/-- Evaluate the straightened Hom kernel at its two specified endpoints
(F l.817–826). -/
theorem unmateKernel_app (x : C.Obj) (y : D.Obj) :
    A.unmateKernel.app x y = A.unmate x y := by
  unfold unmateKernel
  rfl

private theorem bimoduleHom_ext {P Q : Bimodule C D} {φ ψ : Bimodule.Hom P Q}
    (h : ∀ x y, φ.app x y = ψ.app x y) : φ = ψ := by
  cases φ with
  | mk f f₁ f₂ =>
    cases ψ with
    | mk g g₁ g₂ =>
      have hfg : f = g := funext fun x => funext fun y => h x y
      cases hfg
      rfl

/-- Turning and straightening cancel as a map of both module actions
(F l.817–826). -/
theorem unmateKernel_comp_mateKernel :
    A.unmateKernel.comp A.mateKernel = Bimodule.Hom.id (Bimodule.ofFunctor F) :=
  bimoduleHom_ext fun x y => GComplex.Hom.ext (LinearMap.ext (A.unmate_mate x y))

/-- Straightening and turning cancel as a map of both module actions
(F l.817–826). -/
theorem mateKernel_comp_unmateKernel :
    A.mateKernel.comp A.unmateKernel = Bimodule.Hom.id ((Bimodule.diagonal C).restrictTarget G) :=
  bimoduleHom_ext fun x y => GComplex.Hom.ext (LinearMap.ext (A.mate_unmate x y))

/-- Agreement of the normalized units implies agreement of the full
mate maps, with both exterior actions (F l.819–826 and 1539–1545). -/
theorem mateKernel_eq_of_unit_eq (B : NormalizedAdjunction F G)
    (h : ∀ x, A.unit x = B.unit x) : A.mateKernel = B.mateKernel := by
  apply bimoduleHom_ext
  intro x y
  apply GComplex.Hom.ext
  refine LinearMap.ext fun f => ?_
  change (D.Hom (F.obj x) y).V at f
  change (A.mate x y).f f = (B.mate x y).f f
  rw [mate_apply, mate_apply, h x]

private theorem comp_id_self {E H : DGCat k} (P : Bimodule E H) :
    (Bimodule.Hom.id P).comp (Bimodule.Hom.id P) = Bimodule.Hom.id P := by
  cases P
  rfl

/-- Tensoring the two comparisons with an exterior module on the right
preserves cancellation on all bar lengths (F l.745–760 and 825–826). -/
theorem rightBar_unmate_mate {E : DGCat k} (Q : Bimodule D E) (x : C.Obj) (z : E.Obj)
    (v : (Bimodule.tensorObj (Bimodule.ofFunctor F) Q x z).V) :
    (Bimodule.tensorMap A.unmateKernel (Bimodule.Hom.id Q) x z).f
      ((Bimodule.tensorMap A.mateKernel (Bimodule.Hom.id Q) x z).f v) = v := by
  rw [Bimodule.tensorMap_comp, A.unmateKernel_comp_mateKernel, comp_id_self, Bimodule.tensorMap_id]

/-- The inverse cancellation on a bar with an exterior module on the right. -/
theorem rightBar_mate_unmate {E : DGCat k} (Q : Bimodule D E) (x : C.Obj) (z : E.Obj)
    (v : (Bimodule.tensorObj ((Bimodule.diagonal C).restrictTarget G) Q x z).V) :
    (Bimodule.tensorMap A.mateKernel (Bimodule.Hom.id Q) x z).f
      ((Bimodule.tensorMap A.unmateKernel (Bimodule.Hom.id Q) x z).f v) = v := by
  rw [Bimodule.tensorMap_comp, A.mateKernel_comp_unmateKernel, comp_id_self, Bimodule.tensorMap_id]

/-- Tensoring the two comparisons with an exterior module on the left
preserves cancellation on all bar lengths (F l.745–760 and 825–826). -/
theorem leftBar_unmate_mate {E : DGCat k} (P : Bimodule E C) (z : E.Obj) (y : D.Obj)
    (v : (Bimodule.tensorObj P (Bimodule.ofFunctor F) z y).V) :
    (Bimodule.tensorMap (Bimodule.Hom.id P) A.unmateKernel z y).f
      ((Bimodule.tensorMap (Bimodule.Hom.id P) A.mateKernel z y).f v) = v := by
  rw [Bimodule.tensorMap_comp, A.unmateKernel_comp_mateKernel, comp_id_self, Bimodule.tensorMap_id]

/-- The inverse cancellation on a bar with an exterior module on the left. -/
theorem leftBar_mate_unmate {E : DGCat k} (P : Bimodule E C) (z : E.Obj) (y : D.Obj)
    (v : (Bimodule.tensorObj P ((Bimodule.diagonal C).restrictTarget G) z y).V) :
    (Bimodule.tensorMap (Bimodule.Hom.id P) A.mateKernel z y).f
      ((Bimodule.tensorMap (Bimodule.Hom.id P) A.unmateKernel z y).f v) = v := by
  rw [Bimodule.tensorMap_comp, A.mateKernel_comp_unmateKernel, comp_id_self, Bimodule.tensorMap_id]

/-- A length-zero pairing in the exterior bar changes only by taking
the mate of the actual coefficient at its marked cut object
(F l.266 and 812–826). -/
theorem rightBar_mate_pair {E : DGCat k} (Q : Bimodule D E) (x : C.Obj) (y : D.Obj) (z : E.Obj)
    (q : (Q.obj y z).V) (f : (D.Hom (F.obj x) y).V) :
    (Bimodule.tensorMap A.mateKernel (Bimodule.Hom.id Q) x z).f
      ((barPair (Q.right z) ((Bimodule.ofFunctor F).left x) y).f (q ⊗ₜ[k] f)) =
    (barPair (Q.right z) (((Bimodule.diagonal C).restrictTarget G).left x) y).f
      (q ⊗ₜ[k] (A.mate x y).f f) :=
  Bimodule.tensorMap_pair A.mateKernel (Bimodule.Hom.id Q) x z y q f

section SelfCut

variable {L R : DGFunctor C C} (B : NormalizedAdjunction L R)

/-- On a self-cut, turning and straightening cancel on the full normalized
cyclic chains (F l.263–266 and 817–826). -/
theorem trace_unmate_mate :
    (Trace.mapHom B.unmateKernel).comp (Trace.mapHom B.mateKernel) =
      GComplex.Hom.id (Trace.complex (Bimodule.ofFunctor L)) := by
  rw [← Trace.mapHom_comp, B.unmateKernel_comp_mateKernel, Trace.mapHom_id]

/-- The inverse cancellation on the full normalized cyclic chains. -/
theorem trace_mate_unmate :
    (Trace.mapHom B.mateKernel).comp (Trace.mapHom B.unmateKernel) =
      GComplex.Hom.id (Trace.complex ((Bimodule.diagonal C).restrictTarget R)) := by
  rw [← Trace.mapHom_comp, B.mateKernel_comp_unmateKernel, Trace.mapHom_id]

open Classical in
/-- The comparison inserts the mate of the same marked input in the
length-zero summand of the normalized cyclic bar (F l.266 and 821–826). -/
theorem trace_mate_insert (x : C.Obj) (f : (C.Hom (L.obj x) x).V) :
    (Trace.mapHom B.mateKernel).f (Trace.insertZero (Bimodule.ofFunctor L) x f) =
      Trace.insertZero ((Bimodule.diagonal C).restrictTarget R) x ((B.mate x x).f f) := by
  let P := Bimodule.ofFunctor L
  let Q := (Bimodule.diagonal C).restrictTarget R
  let φ := B.mateKernel
  change (DirectSum.lmap (fun n => Trace.layerMap φ n))
      (DirectSum.lof k ℕ (Trace.Layer P) 0
        (DirectSum.lof k C.Obj (fun a => ↥(Trace.Tail P a 0 a)) x f)) =
    DirectSum.lof k ℕ (Trace.Layer Q) 0
      (DirectSum.lof k C.Obj (fun a => ↥(Trace.Tail Q a 0 a)) x ((B.mate x x).f f))
  rw [DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k ℕ (Trace.Layer Q) 0)
    (DirectSum.lmap_lof (fun a => Trace.tailMap φ a 0 a) x f)

end SelfCut

end NormalizedAdjunction

end ExoticS4.Strict
