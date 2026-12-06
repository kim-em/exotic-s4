module

public import ExoticS4.Lib.Homological.DGCat.MarkedCoefficientReduction
public import ExoticS4.Lib.Homological.DGCat.TranslatedBar

/-! # Changing the marked Hom coordinates of a collar placement (X l.7739–7745,
7997–8001). The infinitesimal coefficient has bidegree (2,-2). -/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex Strict TensorProduct

variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- The derivative on a strict system of Hom coordinates for translation
(X l.5467–5469, 6072). Its chain and degree conditions are on every Hom. -/
structure HomDerivation (C : DGCat k) where
  /-- The coefficient of the even parameter. -/
  deriv : ∀ a b, GComplex.Hom (C.Hom a b) (C.Hom a b).etaShift
  unit : ∀ a, (deriv a a).f (C.id a) = 0
  leibniz : ∀ a b c f g, (deriv a c).f (C.compL a b c g f) =
    C.compL a b c g ((deriv a b).f f) + C.compL a b c ((deriv b c).f g) f

namespace HomDerivation

variable (δ : HomDerivation C)

/-- Translation by `rη` on one marked Hom (X l.5074–5078). -/
def shiftHom (r : k) (a b : C.Obj) :
    GComplex.Hom (C.Hom a b).dualNumbers (C.Hom a b).dualNumbers where
  f := (LinearMap.fst k (C.Hom a b).V (C.Hom a b).V).prod
    (LinearMap.snd k (C.Hom a b).V (C.Hom a b).V +
      r • ((δ.deriv a b).f ∘ₗ LinearMap.fst k (C.Hom a b).V (C.Hom a b).V))
  comm := LinearMap.ext fun x => Prod.ext rfl
    (show (C.Hom a b).d x.2 + r • (δ.deriv a b).f ((C.Hom a b).d x.1) =
      (C.Hom a b).d (x.2 + r • (δ.deriv a b).f x.1) from by
        rw [map_add, map_smul, (δ.deriv a b).comm_apply])
  deg_le h q _ hx := ⟨hx.1, add_mem hx.2 (Submodule.smul_mem _ r ((δ.deriv a b).deg_le h q hx.1))⟩

@[simp] theorem shiftHom_apply (r : k) (a b : C.Obj) (x : (C.Hom a b).dualNumbers.V) :
    (δ.shiftHom r a b).f x = (x.1, x.2 + r • (δ.deriv a b).f x.1) := rfl

/-- The coordinate change is a dg functor on the whole split category
(X l.7744–7745). Its inverse is obtained with the opposite parameter. -/
def shift (r : k) : DGFunctor C.dualNumbers C.dualNumbers where
  obj := fun a => a
  map := δ.shiftHom r
  map_id a := Prod.ext rfl (show 0 + r • (δ.deriv a a).f (C.id a) = 0 from by
    rw [δ.unit, smul_zero, add_zero])
  map_comp a b c f g := by
    exact Prod.ext rfl (show
      C.compL a b c g.1 f.2 + C.compL a b c g.2 f.1 + r • (δ.deriv a c).f (C.compL a b c g.1 f.1) =
      C.compL a b c g.1 (f.2 + r • (δ.deriv a b).f f.1) +
        C.compL a b c (g.2 + r • (δ.deriv b c).f g.1) f.1 from by
          simp [δ.leibniz, smul_add, add_assoc, add_left_comm])

variable (ε : HomDerivation D) (F : DGFunctor C D)

/-- The translated placement has an inverse change of collar coordinates and
a forward change of bank coordinates (X l.7744–7745, 7997–8001). -/
def placement : DGFunctor C.dualNumbers D.dualNumbers :=
  (((δ.shift (-1)).comp F.dualNumbers).comp (ε.shift 1))

/-- The first jet of the placement on an arbitrary collar Hom, including
the compensation for translation of its input (X l.5467–5469, 7997–8001). -/
theorem placement_apply (a b : C.Obj) (x : (C.Hom a b).dualNumbers.V) :
    ((δ.placement ε F).map a b).f x =
      ((F.map a b).f x.1, (F.map a b).f x.2 - (F.map a b).f ((δ.deriv a b).f x.1) +
        (ε.deriv (F.obj a) (F.obj b)).f ((F.map a b).f x.1)) := by
  exact Prod.ext rfl (show (F.map a b).f (x.2 + (-1 : k) • (δ.deriv a b).f x.1) +
      (1 : k) • (ε.deriv _ _).f ((F.map a b).f x.1) = _ from by simp [sub_eq_add_neg])

/-- The marked square on every collar Hom, before imposing either bar
balance (X l.7997–8001). -/
theorem placement_shift (a b : C.Obj) (x : (C.Hom a b).dualNumbers.V) :
    ((δ.placement ε F).map a b).f ((δ.shiftHom 1 a b).f x) =
      (ε.shiftHom 1 (F.obj a) (F.obj b)).f ((F.dualNumbers.map a b).f x) := by
  exact (δ.placement_apply ε F a b _).trans (Prod.ext rfl (show
    (F.map a b).f (x.2 + (1 : k) • (δ.deriv a b).f x.1) - (F.map a b).f ((δ.deriv a b).f x.1) +
      (ε.deriv _ _).f ((F.map a b).f x.1) =
      (F.map a b).f x.2 + (1 : k) • (ε.deriv _ _).f ((F.map a b).f x.1) from by simp))

/-- Both incident actions on arbitrary translated bank Homs, with the
other end free (X l.7997–8001). This includes non-endomorphism letters. -/
theorem collar_faces (a b : C.Obj) (d : D.Obj) (s : (C.Hom a b).dualNumbers.V)
    (x : (D.Hom d (F.obj a)).dualNumbers.V) (y : (D.Hom (F.obj b) d).dualNumbers.V) :
    let u := ((δ.placement ε F).map a b).f ((δ.shiftHom 1 a b).f s)
    let v := (F.dualNumbers.map a b).f s
    D.dualNumbers.compL d (F.obj a) (F.obj b) u ((ε.shiftHom 1 _ _).f x) =
      (ε.shiftHom 1 _ _).f (D.dualNumbers.compL d (F.obj a) (F.obj b) v x) ∧
    D.dualNumbers.compL (F.obj a) (F.obj b) d ((ε.shiftHom 1 _ _).f y) u =
      (ε.shiftHom 1 _ _).f (D.dualNumbers.compL (F.obj a) (F.obj b) d y v) :=
  have h := δ.placement_shift ε F a b s
  ⟨(congrArg (fun z =>
      D.dualNumbers.compL d (F.obj a) (F.obj b) z ((ε.shiftHom 1 _ _).f x)) h).trans
      ((ε.shift 1).map_comp _ _ _ x ((F.dualNumbers.map a b).f s)).symm,
    (congrArg (D.dualNumbers.compL (F.obj a) (F.obj b) d ((ε.shiftHom 1 _ _).f y)) h).trans
      ((ε.shift 1).map_comp _ _ _ ((F.dualNumbers.map a b).f s) y).symm⟩

/-- Reduction of the conjugated placement recovers the specified ordinary Hom
map, between the two marked objects (X l.7739–7745). -/
theorem reduce_placement (a b : C.Obj) (x : (C.Hom a b).dualNumbers.V) :
    (((δ.placement ε F).map a b).f x).1 = (F.map a b).f x.1 := rfl

/-- The conjugated dg square supplies the actual comparison of graphs
in the strict presentation (X l.7997–8001). -/
theorem placement_square : (F.dualNumbers.comp (ε.shift 1)) =
    (δ.shift 1).comp (δ.placement ε F) :=
  Eq.mpr (DGFunctor.mk.injEq _ _ _ _ _ _ _ _)
    ⟨rfl, heq_of_eq (funext fun a => funext fun b =>
      GComplex.Hom.ext (LinearMap.ext fun x => (δ.placement_shift ε F a b x).symm))⟩

/-- The conjugated placement acts rowwise on the coefficient resolution.
Together with `reduce_placement` this is the marked *derived* reduction of
the arrow in these Hom coordinates (X l.7739–7745, 7997–8001). -/
theorem placement_coefficientD (a b : C.Obj) (x : ℕ → (C.Hom a b).dualNumbers.V) (n : ℕ) :
    let f := ((δ.placement ε F).map a b)
    f.f ((C.Hom a b).coefficientD x n) =
      (D.Hom (F.obj a) (F.obj b)).coefficientD (fun j => f.f (x j)) n :=
  let f : GComplex.Hom (C.Hom a b).dualNumbers (D.Hom (F.obj a) (F.obj b)).dualNumbers :=
    (δ.placement ε F).map a b
  have split (A : GComplex k) (z : ℕ → A.dualNumbers.V) :
      A.coefficientD z n = (-1 : k)^n • A.dualNumbers.d (z n) + (0, (z (n+1)).1) :=
    Prod.ext (add_zero _).symm rfl
  have eta : f.f (0, (x (n+1)).1) = (0, (f.f (x (n+1))).1) :=
    (δ.placement_apply ε F a b _).trans (Prod.ext (map_zero _)
      (show (F.map a b).f _ - (F.map a b).f ((δ.deriv a b).f 0) + (ε.deriv _ _).f ((F.map a b).f 0)
          = (F.map a b).f (x (n+1)).1 from by simp))
  calc
    _ = f.f ((-1 : k)^n • (C.Hom a b).dualNumbers.d (x n) + (0, (x (n+1)).1)) :=
      congrArg f.f (split _ x)
    _ = (-1 : k)^n • (D.Hom (F.obj a) (F.obj b)).dualNumbers.d (f.f (x n)) +
        (0, (f.f (x (n+1))).1) := by rw [map_add, map_smul, f.comm_apply, eta]
    _ = _ := (split (D.Hom (F.obj a) (F.obj b)) (fun j => f.f (x j))).symm

/-- Translate the right bank over the translated collar in the two-sided
bar (X l.7997–8001). Every component is a map of Hom complexes. -/
def rightBank (d : D.Obj) :
    (F.dualNumbers.restrictRight (D.dualNumbers.coyoneda d)).Hom
      ((δ.shift 1).restrictRight ((δ.placement ε F).restrictRight (D.dualNumbers.coyoneda d))) where
  app a := ε.shiftHom 1 (F.obj a) d
  natural a b s m := (δ.collar_faces ε F a b d s 0 m).2.symm

/-- Translate the left bank over the same collar. Both endpoint maps can
be inserted in the full bar functor (X l.7997–8001). -/
def leftBank (d : D.Obj) :
    (F.dualNumbers.restrictLeft (D.dualNumbers.yoneda d)).Hom
      ((δ.shift 1).restrictLeft ((δ.placement ε F).restrictLeft (D.dualNumbers.yoneda d))) where
  app a := ε.shiftHom 1 d (F.obj a)
  natural a b s x := (δ.collar_faces ε F a b d s x 0).1.symm

/-- The full two-sided collar bar map on representable bank Homs. The
two banks may have different placements and unrelated residual objects.
Here the bar is taken after restriction to the ground ring; coefficient
reduction over the dual numbers is computed separately (X l.7997–8001). -/
noncomputable def collarBar {B : DGCat k} (ζ : HomDerivation B) (G : DGFunctor C B)
    (d : D.Obj) (b : B.Obj) :=
  (δ.shift 1).pushBarTensor (δ.rightBank ε F d) (δ.leftBank ζ G b)

end HomDerivation
/-- Extend an ordinary cohomological sheet at its named object
(X l.8080–8087). -/
abbrev constantClass (C : DGCat k) (a : C.Obj) (p : (C.Hom a a).H) :=
  (C.dualNumbersIncl.map a a).mapH p

private theorem constant_comp_snd (a b : D.Obj) (p : (D.Hom b b).H)
    (x : (D.Hom a b).dualNumbers.H) :
    let snd := (Hom.snd (D.Hom a b) (D.Hom a b).etaShift).mapH
    snd ((D.dualNumbers.comp a b b).mapH₂ (constantClass D b p) x) =
      (D.comp a b b).mapH₂ p (snd x) :=
  match exists_cls p, exists_cls x with
  | ⟨v, hv, hp⟩, ⟨z, hz, hx⟩ =>
    have hz' : (D.Hom a b).d z.2 = 0 := congrArg Prod.snd hz
    have eqv : ((D.dualNumbers.comp a b b).f ((v, 0) ⊗ₜ[k] z)).2 = D.compL a b b v z.2 :=
      show D.compL a b b v z.2 + D.compL a b b 0 z.1 = _ from by rw [LinearMap.map_zero₂, add_zero]
    hp ▸ hx ▸ (((D.dualNumbers.comp a b b).mapH₂_cls ((D.dualNumbersIncl.map b b).map_closed hv) hz)
      |> fun h => (congrArg (Hom.snd (D.Hom a b) (D.Hom a b).etaShift).mapH h).trans
        ((cls_congr (D.Hom a b) _ _ eqv).trans ((D.comp a b b).mapH₂_cls hv hz').symm))

private theorem comp_constant_snd (a b : D.Obj) (p : (D.Hom a a).H)
    (x : (D.Hom a b).dualNumbers.H) :
    let snd := (Hom.snd (D.Hom a b) (D.Hom a b).etaShift).mapH
    snd ((D.dualNumbers.comp a a b).mapH₂ x (constantClass D a p)) =
      (D.comp a a b).mapH₂ (snd x) p :=
  match exists_cls p, exists_cls x with
  | ⟨v, hv, hp⟩, ⟨z, hz, hx⟩ =>
    have hz' : (D.Hom a b).d z.2 = 0 := congrArg Prod.snd hz
    have eqv : ((D.dualNumbers.comp a a b).f (z ⊗ₜ[k] (v, 0))).2 = D.compL a a b z.2 v :=
      show D.compL a a b z.1 0 + D.compL a a b z.2 v = _ from by rw [map_zero, zero_add]
    hp ▸ hx ▸ (congrArg (Hom.snd (D.Hom a b) (D.Hom a b).etaShift).mapH
      ((D.dualNumbers.comp a a b).mapH₂_cls hz ((D.dualNumbersIncl.map a a).map_closed hv))).trans
        ((cls_congr (D.Hom a b) _ _ eqv).trans ((D.comp a a b).mapH₂_cls hz' hv).symm)

/-- Naturality of the cohomological composition with the actual dg arrow
(X l.7997–8001). -/
theorem DGFunctor.mapH_compL (F : DGFunctor C D) (a b c : C.Obj)
    (g : (C.Hom b c).H) (f : (C.Hom a b).H) :
    (F.map a c).mapH ((C.comp a b c).mapH₂ g f) =
      (D.comp (F.obj a) (F.obj b) (F.obj c)).mapH₂ ((F.map b c).mapH g) ((F.map a b).mapH f) :=
  Hom.mapH₂_natural _ _ (F.map b c) (F.map a b) (F.map a c) (fun g f => F.map_comp a b c f g) g f

/-- A central family on the reduced cohomology lifts centrally on every
Hom of the marked coefficient model (X l.8081–8087). -/
theorem constantClass_central (p : ∀ a, (D.Hom a a).H)
    (hp : ∀ a b (x : (D.Hom a b).H), (D.comp a b b).mapH₂ (p b) x = (D.comp a a b).mapH₂ x (p a))
    (a b : D.Obj) (x : (D.Hom a b).dualNumbers.H) :
    (D.dualNumbers.comp a b b).mapH₂ (constantClass D b (p b)) x =
      (D.dualNumbers.comp a a b).mapH₂ x (constantClass D a (p a)) :=
  have red (d : D.Obj) : (D.dualNumbersReduce.map d d).mapH (constantClass D d (p d)) = p d :=
    match exists_cls (p d) with | ⟨_, _, h⟩ => h ▸ rfl
  (prod_jointlyQuasiIso (D.Hom a b) (D.Hom a b).etaShift).1 (Prod.ext
    ((D.dualNumbersReduce.mapH_compL a b b (constantClass D b (p b)) x).trans
      ((congrArg (fun z => (D.comp a b b).mapH₂ z ((D.dualNumbersReduce.map a b).mapH x))
        (red b)).trans
      ((hp a b _).trans ((congrArg ((D.comp a a b).mapH₂ ((D.dualNumbersReduce.map a b).mapH x))
        (red a).symm).trans
          (D.dualNumbersReduce.mapH_compL a a b x (constantClass D a (p a))).symm))))
    ((constant_comp_snd a b (p b) x).trans ((hp _ _ _).trans (comp_constant_snd a b (p a) x).symm)))

/-- Idempotence is preserved by constant extension of coefficients
(X l.8081–8087). -/
theorem constantClass_idempotent (C : DGCat k) (a : C.Obj) (p : (C.Hom a a).H)
    (hp : (C.comp a a a).mapH₂ p p = p) :
    (C.dualNumbers.comp a a a).mapH₂ (constantClass C a p) (constantClass C a p) =
      constantClass C a p :=
  (C.dualNumbersIncl.mapH_compL a a a p p).symm.trans (congrArg (C.dualNumbersIncl.map a a).mapH hp)

/-- On the conjugated unprojected arrow, the central lifts at both ends
of its graph agree, including at residual objects (X l.7997–8001, 8081–8087).
Only the *ordinary* sheet identification is an input. -/
theorem HomDerivation.placement_graph_sheet (δ : HomDerivation C) (ε : HomDerivation D)
    (F : DGFunctor C D) (p : ∀ a, (C.Hom a a).H) (q : ∀ b, (D.Hom b b).H)
    (hp : ∀ a, (C.comp a a a).mapH₂ (p a) (p a) = p a)
    (hq : ∀ b, (D.comp b b b).mapH₂ (q b) (q b) = q b)
    (central : ∀ b d (x : (D.Hom b d).H),
      (D.comp b d d).mapH₂ (q d) x = (D.comp b b d).mapH₂ x (q b))
    (placed : ∀ a, (F.map a a).mapH (p a) = q (F.obj a))
    (a : C.Obj) (d : D.Obj) (x : ((Bimodule.ofFunctor (δ.placement ε F)).obj a d).H) :
    let graph := Bimodule.ofFunctor (δ.placement ε F)
    (graph.act a d d).mapH₂ (constantClass D d (q d)) x =
      ((graph.right d).act a a).mapH₂ x (constantClass C a (p a)) :=
  (δ.placement ε F).graph_sheet_of_reduction D.dualNumbersReduce
    (fun a => constantClass C a (p a)) (fun d => constantClass D d (q d))
    (fun a => constantClass_idempotent C a _ (hp a))
    (fun d => constantClass_idempotent D d _ (hq d))
    (constantClass_central q central) (dualNumbersReduce_coh_squareZero D)
    (fun b =>
      have left : (D.dualNumbersReduce.map (F.obj b) (F.obj b)).mapH
          (((δ.placement ε F).map b b).mapH (constantClass C b (p b))) = (F.map b b).mapH (p b) :=
        match exists_cls (p b) with | ⟨_, _, h⟩ => h ▸ rfl
      have right : (D.dualNumbersReduce.map (F.obj b) (F.obj b)).mapH
          (constantClass D (F.obj b) (q (F.obj b))) = q (F.obj b) :=
        match exists_cls (q (F.obj b)) with | ⟨_, _, h⟩ => h ▸ rfl
      left.trans ((placed b).trans right.symm)) a d x

end ExoticS4.DGCat
