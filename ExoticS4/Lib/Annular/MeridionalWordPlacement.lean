module

public import ExoticS4.Lib.Strict.TraceComplex
public import ExoticS4.Lib.Annular.MeridionalBankFaces

/-!
# Placement on cyclic strings of generating disk arrows

A geometric chain placement must respect the differential, including the two
boundary faces, on words of every length (F 549–576, X 1752–1765). Over a fixed
disk, generators for its individual chain modules suffice for all these tests.
The unrestricted closing coefficient and every suspended arrow are retained.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open DGCat Strict
variable {k : Type} [CommRing k] {C : DGCat k}
local notation "Δ" => Bimodule.diagonal C

/-- Available geometric generators on the chains of each open Hom, including
nonclosed arrows. Coverage is required only for one slot (F 549–576). -/
structure DiskLetters (C : DGCat k) where
  /-- Chain generators available for the morphism from the first web to the second (F 549–576). -/
  letter : ∀ a b, Set (C.Hom a b).V
  span : ∀ a b, Submodule.span k (letter a b) = ⊤

variable (S : DiskLetters C)

/-- A composable string with the indicated closing coefficient (X 1752–1758). -/
inductive DiskLetters.Word (S : DiskLetters C) (a : C.Obj) : ℕ → C.Obj → Type
  | coeff {b} (x : S.letter a b) : S.Word a 0 b
  | cons {n b c} (f : S.letter b c) (t : S.Word a n b) : S.Word a (n + 1) c

variable {S} {a b : C.Obj} {n : ℕ}

/-- Evaluate the string before reducing any identity slots (X 1752–1760). -/
def DiskLetters.Word.raw : ∀ {n b}, S.Word a n b → (barT ((Δ).left a) n b).V
  | _, _, .coeff x => x.val
  | _, _, .cons f t => barGen C _ _ _ f.val t.raw

/-- Close the word and project to the full normalized diagonal trace (X 1752–1760). -/
def DiskLetters.Word.close (t : S.Word a n a) : (Trace.complex Δ).V :=
  Trace.normalize Δ (GComplex.sumIncl (Trace.rawLayerComplex Δ) n
    (GComplex.sumIncl (fun b => barT ((Δ).left b) n b) a t.raw))

variable {V : Type} [AddCommGroup V] [Module k V]

private theorem raw_ext {f g : (barT ((Δ).left a) n b).V →ₗ[k] V}
    (test : ∀ w : S.Word a n b, f w.raw = g w.raw) : f = g := by
  induction n generalizing b with
  | zero => exact LinearMap.ext_on (S.span a b) fun x hx => test (.coeff ⟨x, hx⟩)
  | succ n ih =>
    refine barStep_ext fun b' u x => ?_
    let put := barGen C (barT ((Δ).left a) n) b b'
    exact LinearMap.congr_fun (LinearMap.ext_on (f := f ∘ₗ put.flip x) (g := g ∘ₗ put.flip x)
      (S.span b' b) (fun z hz => LinearMap.congr_fun
        (ih (f := f ∘ₗ put z) (g := g ∘ₗ put z) (fun t => test (.cons ⟨z, hz⟩ t))) x)) u

/-- Agreement on cyclic strings of the placed generators detects equality
on every normalized chain (F 549–576, X 1752–1765). -/
theorem DiskLetters.trace_ext (S : DiskLetters C) {f g : (Trace.complex Δ).V →ₗ[k] V}
    (test : ∀ n a (w : S.Word a n a), f w.close = g w.close) : f = g := by
  let lift n a := GComplex.sumIncl (Trace.rawLayerComplex Δ) n ∘ₗ
    GComplex.sumIncl (fun b => barT ((Δ).left b) n b) a
  have h : f ∘ₗ Trace.normalize Δ = g ∘ₗ Trace.normalize Δ :=
    GComplex.sum_ext fun n z => LinearMap.congr_fun (GComplex.sum_ext
      (f := (f ∘ₗ Trace.normalize Δ) ∘ₗ GComplex.sumIncl (Trace.rawLayerComplex Δ) n)
      (g := (g ∘ₗ Trace.normalize Δ) ∘ₗ GComplex.sumIncl (Trace.rawLayerComplex Δ) n)
      fun a x => LinearMap.congr_fun (raw_ext
        (f := f ∘ₗ Trace.normalize Δ ∘ₗ lift n a) (g := g ∘ₗ Trace.normalize Δ ∘ₗ lift n a)
        (test n a)) x) z
  exact LinearMap.ext ((Trace.normalize_surjective Δ).forall.mpr fun x => LinearMap.congr_fun h x)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate raw cyclic placements and descend them through scalar identity
slots. The resulting linear placement on normalized chains is unique already
from its values on the geometric words (F 549–576, X 1752–1760). -/
theorem DiskLetters.existsUnique_placement (S : DiskLetters C)
    (read : ∀ n a, (barT ((Δ).left a) n a).V →ₗ[k] V)
    (degen : ∀ n a, Trace.VanishesOnDegenTail Δ a n (read n a)) :
    ∃! f : (Trace.complex Δ).V →ₗ[k] V, ∀ n a (w : S.Word a n a), f w.close = read n a w.raw := by
  classical
  let tail n a := Trace.liftNormalizeTail Δ a n (read n a) (degen n a)
  let layer n := DirectSum.toModule k C.Obj V fun a => (tail n a).val
  let f := DirectSum.toModule k ℕ V layer
  have hf n a (w : S.Word a n a) : f w.close = read n a w.raw := by
    rw [DiskLetters.Word.close, Trace.normalize_incl, Trace.normalizeLayer_incl]
    let y := Trace.normalizeTail Δ a n a w.raw
    let z := DirectSum.lof k C.Obj (fun b => Trace.Tail Δ b n b) a y
    have outer : f (DirectSum.lof k ℕ (Trace.Layer Δ) n z) = layer n z :=
      DirectSum.toModule_lof k (M := Trace.Layer Δ) n z
    have inner : layer n z = (tail n a).val y :=
      DirectSum.toModule_lof k (M := fun b => Trace.Tail Δ b n b) a y
    have incl : GComplex.sumIncl (Trace.layerComplex Δ) n z =
        DirectSum.lof k ℕ (Trace.Layer Δ) n z := by
      exact lof_dec_irrel (k := k) (N := Trace.Layer Δ) _ _ n z
    exact (congrArg f incl).trans (outer.trans (inner.trans
      (LinearMap.congr_fun (tail n a).property w.raw)))
  exact ⟨f, hf, fun g hg => S.trace_ext fun n a w => (hg n a w).trans (hf n a w).symm⟩

/-- An independently specified degree-preserving placement defines a
chain map if the signed differential agrees on the geometric words. The test
uses the full cyclic differential, including internal and wrapping faces
(F 549–576, X 1752–1760). -/
def DiskLetters.chainPlacement (S : DiskLetters C) {X : GComplex k}
    (f : (Trace.complex Δ).V →ₗ[k] X.V)
    (grade : ∀ h q, (Trace.complex Δ).deg h q ≤ (X.deg h q).comap f)
    (test : ∀ n a (w : S.Word a n a), f ((Trace.complex Δ).d w.close) = X.d (f w.close)) :
    GComplex.Hom (Trace.complex Δ) X :=
  ⟨f, S.trace_ext test, grade⟩

/-- Stacking in two independently marked disk cuts is detected on pairs of
geometric words of arbitrary, independently varying lengths (X 1752–1760). -/
theorem DiskLetters.stack_ext {C' : DGCat k} (S : DiskLetters C) (T : DiskLetters C')
    {f g : (Trace.complex Δ).V →ₗ[k] (Trace.complex (Bimodule.diagonal C')).V →ₗ[k] V}
    (test : ∀ n a (v : S.Word a n a) m b (w : T.Word b m b),
      f v.close w.close = g v.close w.close) : f = g :=
  S.trace_ext fun n a v => T.trace_ext (test n a v)

end ExoticS4.Annular.MeridionalCut

namespace ExoticS4.Gl2.Annular.MeridionalBank

open CategoryTheory Tangle Tangle.MatchingModel ExoticS4.Annular.MeridionalCut

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  (P : Pigments R) (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

local notation "D" => matchingDisk hT r
local notation "arc" => Matching.toArc P k r

/-- In the matching disk, the individual letters can all be represented
from homogeneous foam representatives before reduction. Hence the word and
stacking tests cover the full normalized matching chains in every length
(F 1198–1211, X 1758–1765). -/
def foamLetters : DiskLetters D where
  letter a b := {x | ∃ (q : ℤ) (f : obj P (arc a) 0 ⟶ obj P (arc b) q),
    read P hT r ((FoamCat₀.reduce P k _).map f) = x}
  span a b := by
    apply top_unique
    refine (Arc₀.isInternal_homDeg hT (arc a) (arc b)).submodule_iSup_eq_top.ge.trans
      (iSup_le fun q x hx => ?_)
    have hdeg : x ∈ Arc₀.homDeg hT (arc a) (arc b) (q - 0) := by simpa only [sub_zero] using hx
    obtain ⟨g, hg⟩ := (reducedHomEquiv P hT (arc a) (arc b) 0 q).surjective ⟨x, hdeg⟩
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := obj P (arc a) 0) (Y := obj P (arc b) q) g
    exact Submodule.subset_span (R := k) (M := ((D).Hom a b).V) ⟨q, f, congrArg Subtype.val hg⟩

end ExoticS4.Gl2.Annular.MeridionalBank
