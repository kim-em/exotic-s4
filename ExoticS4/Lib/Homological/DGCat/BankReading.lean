module

public import ExoticS4.Lib.Homological.DGCat.BankDifferential
public import ExoticS4.Lib.Homological.DGCat.Yoneda
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Extending a collared reading from bar strings

F 561–576 composes the two bank arrows through the balance, retaining strings of
intermediate arrows in the comparison with the representable. Here the target
complex is independently specified. The inputs for extension are multilinear
readings and differential and stacking tests on individual strings.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- A left bank coefficient preceded by a composable string of suspended band
arrows, listed from the right bank towards the left bank (F 569–574). -/
inductive BankTail (L : C.LeftModule) : ℕ → C.Obj → Type where
  | nil (a : C.Obj) (l : (L.obj a).V) : BankTail L 0 a
  | cons {n : ℕ} {a b : C.Obj} (f : (C.Hom b a).V) (t : BankTail L n b) :
      BankTail L (n + 1) a

variable {L : C.LeftModule}

/-- The tensor represented by a single string (F 569–574). -/
def BankTail.tensor : {n : ℕ} → {a : C.Obj} → BankTail L n a → (barT L n a).V
  | _, _, .nil _ l => l
  | _, _, .cons (b := b) f t => barGen C _ _ b f t.tensor

private theorem BankTail.ext_linear {W : Type} [AddCommGroup W] [Module k W] :
    ∀ {n a} {f g : (barT L n a).V →ₗ[k] W},
      (∀ t : BankTail L n a, f t.tensor = g t.tensor) → f = g
  | 0, a, _, _, h => LinearMap.ext fun l => h (.nil a l)
  | n + 1, a, f, g, h => barStep_ext (W := barT L n) fun b u z =>
      LinearMap.congr_fun (BankTail.ext_linear
        (f := f ∘ₗ barGen C (barT L n) a b u) (g := g ∘ₗ barGen C (barT L n) a b u)
        (fun t => h (.cons u t))) z

variable (M : C.RightModule) (L : C.LeftModule)

/-- An open two-bank word with independently chosen end coefficients (F 554–575). -/
structure BankWord where
  /-- Number of suspended arrows between the two coefficients. -/
  length : ℕ
  /-- The band incident to the right coefficient. -/
  bank : C.Obj
  /-- The coefficient on the right-module bank (F 254–262). -/
  right : (M.obj bank).V
  /-- Suspended arrows ending at the independently chosen left coefficient. -/
  tail : BankTail L length bank

/-- The word lies in its own endpoint and length summands (F 561–575). -/
def BankWord.chain (w : BankWord M L) : (barTensor M L).V :=
  barLayerIncl M L w.length (layerGen M _ w.bank w.right w.tail.tensor)

variable {M L}

/-- Equality on individual words suffices in an arbitrary target module
(F 569–574). No differential or closure condition is imposed on the letters. -/
theorem BankWord.ext_linear {W : Type} [AddCommGroup W] [Module k W]
    {f g : (barTensor M L).V →ₗ[k] W}
    (h : ∀ w : BankWord M L, f w.chain = g w.chain) : f = g :=
  barTensor_ext fun n z => LinearMap.congr_fun (layerW_ext (M := M) (W := barT L n)
    (f := f ∘ₗ barLayerIncl M L n) (g := g ∘ₗ barLayerIncl M L n)
    fun a m t => LinearMap.congr_fun (BankTail.ext_linear
      (f := f ∘ₗ barLayerIncl M L n ∘ₗ layerGen M _ a m)
      (g := g ∘ₗ barLayerIncl M L n ∘ₗ layerGen M _ a m)
      (fun u => h ⟨n, a, m, u⟩)) t) z

/-- A multilinear placement into an independently chosen Hom. Linearity in
the arrows and the final coefficient is encoded by the iterated tensor
`barT`; each map has its own right bank (F 561–574). -/
abbrev BankEvaluation (M : C.RightModule) (L : C.LeftModule) (D : GComplex k) :=
  ∀ n a, (M.obj a).V →ₗ[k] (barT L n a).V →ₗ[k] D.V

namespace BankEvaluation

variable {D : GComplex k} (e : BankEvaluation M L D)

open Classical in
/-- Sum a placement over the endpoints and finite bar lengths (F 569–574). -/
def total : (barTensor M L).V →ₗ[k] D.V :=
  DirectSum.toModule k ℕ _ fun n => DirectSum.toModule k C.Obj _
    fun a => TensorProduct.lift (e n a)

open Classical in
/-- The extension has the prescribed value on each individual string. -/
theorem total_word (w : BankWord M L) :
    total e w.chain = e w.length w.bank w.right w.tail.tensor :=
  (DirectSum.toModule_lof ..).trans ((DirectSum.toModule_lof ..).trans (TensorProduct.lift.tmul ..))

open Classical in
/-- Evaluate a tensor of a bank coefficient and an arbitrary tail at fixed length. -/
theorem total_gen (n : ℕ) (a : C.Obj) (m : (M.obj a).V) (t : (barT L n a).V) :
    total e (barLayerIncl M L n (layerGen M _ a m t)) = e n a m t :=
  (DirectSum.toModule_lof ..).trans ((DirectSum.toModule_lof ..).trans (TensorProduct.lift.tmul ..))

/-- A placement is tested against the total signed boundary of each *pure*
word. The test includes the internal differential of nonclosed letters on
the same footing as the absorption and composition faces (F 561–574). -/
structure Compatible : Prop where
  degree : ∀ n a h q i j m t, m ∈ (M.obj a).deg i j →
    t ∈ (barT L n a).deg (h - i) (q - j) → e n a m t ∈ D.deg h q
  boundary : ∀ w : BankWord M L, total e ((barTensor M L).d w.chain) =
    D.d (e w.length w.bank w.right w.tail.tensor)

/-- Extend the signed reading to the open Hom on all chains (F 561–574). -/
def chainMap (h : Compatible e) : GComplex.Hom (barTensor M L) D where
  f := total e
  comm := BankWord.ext_linear fun w => (h.boundary w).trans
    (congrArg D.d (total_word e w).symm)
  deg_le p q := barTensor_deg_le fun n _ hx => layerW_deg_le
    (S := (D.deg p q).comap (total e ∘ₗ barLayerIncl M L n))
    (fun a i j m t hm ht => show total e _ ∈ D.deg p q from
      (total_gen e n a m t).symm ▸ h.degree n a p q i j m t hm ht) hx

/-- The signed crossing in the target. Moving the right coefficient across
the suspension introduces its parity (F 554–576). -/
def crossing {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (l : (L.obj a).V) : D.V :=
  e 1 b ((M.obj b).sgn m) (barGen C L.obj b a f l)

/-- The comparison reads a crossing with its suspension sign on chains. -/
theorem total_crossing {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (l : (L.obj a).V) :
    e.total (crossingWord M L m f l) = e.crossing m f l := e.total_gen 1 _ _ _

/-- The length-zero tensor evaluates at its shared middle band. -/
theorem total_pair (a : C.Obj) (m : (M.obj a).V) (l : (L.obj a).V) :
    e.total ((barPair M L a).f (m ⊗ₜ[k] l)) = e 0 a m l := e.total_gen 0 a m l

/-- In the independent target both faces read at their own band, with
opposite signs. All three internal differentials survive (F 554–576). -/
theorem crossing_d (h : Compatible e) {a b : C.Obj}
    (m : (M.obj b).V) (f : (C.Hom a b).V) (l : (L.obj a).V) :
    D.d (e.crossing m f l) =
      e 0 b m (L.actL a b f l) - e 0 a (M.actR a b m f) l -
        e.crossing ((M.obj b).d m) f l -
        e.crossing ((M.obj b).sgn m) ((C.Hom a b).d f) l -
        e.crossing ((M.obj b).sgn m) ((C.Hom a b).sgn f) ((L.obj a).d l) := by
  simpa only [chainMap, total_crossing, crossingWord_d, map_sub, total_pair] using
    ((chainMap e h).comm_apply (crossingWord M L m f l)).symm

section Collar

variable {a : C.Obj} (u : BankEvaluation M (C.yoneda a) D) (h : Compatible u)

/-- The length-zero comparison on the represented collar evaluates the
stationary identity at its own band (F 567–576). -/
def atIdentity : GComplex.Hom (M.obj a) D := (u.chainMap h).comp (yonedaUnit M a)

theorem atIdentity_apply (m : (M.obj a).V) : (u.atIdentity h).f m = u 0 a m (C.id a) :=
  u.total_gen 0 a m (C.id a)

/-- Contract the split-off collar before or after reading the entire string
in an independent target. The difference is the indicated explicit chain
homotopy on arbitrary, possibly nonclosed inputs (F 572–576). -/
theorem collar_homotopy (x : (barTensor M (C.yoneda a)).V) :
    u.total x - (u.atIdentity h).f ((yonedaAug M a).f x) =
      D.d (u.total (yonedaK M a x)) + u.total (yonedaK M a ((barTensor M (C.yoneda a)).d x)) :=
  (map_sub u.total _ _).symm.trans ((congrArg u.total (yonedaK_spec M a x).symm).trans
    ((map_add u.total _ _).trans (congrArg (· + u.total _) ((u.chainMap h).comm_apply _))))

/-- On this represented collar it suffices to compare the identity-band
coefficient. This test uses every length of the open bar (F 574–576). -/
theorem collar_quasiIso_iff : (u.chainMap h).QuasiIso ↔ (u.atIdentity h).QuasiIso := by
  exact (Function.Bijective.of_comp_iff (u.chainMap h).mapH (yonedaUnit_quasiIso M a)).symm.trans
    (Iff.of_eq (congrArg Function.Bijective (funext fun y =>
      (GComplex.Hom.mapH_comp (u.chainMap h) (yonedaUnit M a) y).symm)))

end Collar

end BankEvaluation

end ExoticS4.DGCat

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] (A : GComplex k)

/-- The remaining chain after one homotopy for removing a cut
(F 567–576). Iterating it allows different strings to need different
numbers of subdivisions. -/
def cutRemainder (s : A.V →ₗ[k] A.V) : Module.End k A.V :=
  LinearMap.id - (A.d ∘ₗ s + s ∘ₗ A.d)

private theorem cutRemainder_closed (s : A.V →ₗ[k] A.V) {x : A.V} (hx : A.d x = 0) :
    A.d (cutRemainder A s x) = 0 := by
  simp [cutRemainder, hx]

/-- If the remaining chain eventually vanishes, a closed chain already
bounds before any localization (F 569–576). -/
theorem bounds_of_cutRemainder (s : A.V →ₗ[k] A.V) :
    ∀ n (x : A.V), A.d x = 0 → (cutRemainder A s ^ n) x = 0 → ∃ u, A.d u = x
  | 0, x, _, h => ⟨0, (map_zero _).trans h.symm⟩
  | n + 1, x, hx, h =>
    let ⟨u, hu⟩ := bounds_of_cutRemainder s n (cutRemainder A s x) (cutRemainder_closed A s hx)
      (by simpa only [pow_succ, mul_apply_eq_comp] using h)
    ⟨s x + u, by simp [hu, cutRemainder, hx]⟩

end ExoticS4.GComplex

namespace ExoticS4.DGCat.BankEvaluation

variable {k : Type} [Field k] {C : DGCat k} {M : C.RightModule} {L : C.LeftModule}
  {D : GComplex k} {e : BankEvaluation M L D}

/-- To certify the comparison, a geometric cut homotopy may be tested on
each source word and on a spanning family of the independent target. Its
remainder need only vanish after finitely many iterations on each generator
(F 567–576). -/
theorem quasiIso_of_reductions (h : Compatible e)
    (s : (GComplex.cone (chainMap e h)).V →ₗ[k] (GComplex.cone (chainMap e h)).V)
    (G : Set D.V) (hG : Submodule.span k G = ⊤)
    (hw : ∀ w : BankWord M L, ∃ n : ℕ,
      ((GComplex.cone (chainMap e h)).cutRemainder s ^ n) (w.chain, 0) = 0)
    (hg : ∀ y ∈ G, ∃ n : ℕ,
      ((GComplex.cone (chainMap e h)).cutRemainder s ^ n) (0, y) = 0) :
    (chainMap e h).QuasiIso := by
  let K := GComplex.cone (chainMap e h)
  let r := K.cutRemainder s
  let N := r.maxGenEigenspace 0
  have mem (x : K.V) : x ∈ N ↔ ∃ n : ℕ, (r ^ n) x = 0 := by
    simpa only [zero_smul, sub_zero] using r.mem_maxGenEigenspace 0 x
  let left := LinearMap.inl k (barTensor M L).V D.V
  let right := LinearMap.inr k (barTensor M L).V D.V
  have lhs : N.mkQ ∘ₗ left = 0 := BankWord.ext_linear fun w =>
    (Submodule.Quotient.mk_eq_zero N).mpr ((mem _).mpr (hw w))
  have rhs : Submodule.span k G ≤ N.comap right :=
    Submodule.span_le.mpr fun y hy => (mem _).mpr (hg y hy)
  have allMem (x : K.V) : x ∈ N := by
    have hx := N.add_mem ((Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun lhs x.1))
      (show right x.2 ∈ N from rhs (hG.symm ▸ Submodule.mem_top))
    change (x.1 + 0, 0 + x.2) ∈ N at hx
    simpa only [add_zero, zero_add] using hx
  exact (chainMap e h).quasiIso_of_acyclic_cone (GComplex.acyclic_of_cycles_bound
    fun x hx => ((mem x).mp (allMem x)).elim fun n hn => K.bounds_of_cutRemainder s n x hx hn)

end ExoticS4.DGCat.BankEvaluation
