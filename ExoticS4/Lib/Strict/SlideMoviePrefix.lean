/- The movie convention for the first two endpoint operations, F lines 1346–1354. -/
module

public import ExoticS4.Lib.Strict.SlideEndCoherence
public import ExoticS4.Lib.Strict.TowerCohomology

/-!
# Prescribing the first two terms of a signed slide

A movie comparison supplies a closed object map and its signed naturality
homotopy. The weighted end reads the latter with one minus sign as a shifted
bar operation. Extending the normalized prefix preserves the two maps on
every exterior coefficient.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.EndpointBar

open DGCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A signed movie comparison on objects and single arrows. The homotopy
uses the movie differential `V(f) σ - σ U(f)` (F l.1346–1354). -/
structure SignedMoviePrefix (U V : DGFunctor C D) where
  /-- The prescribed signed object comparison. -/
  slide (a : C.Obj) : (D.Hom (U.obj a) (V.obj a)).V
  /-- The prescribed signed homotopy for a single arrow. -/
  homotopy (a b : C.Obj) : (C.Hom a b).V →ₗ[k] (D.Hom (U.obj a) (V.obj b)).V
  slide_deg a : slide a ∈ (D.Hom (U.obj a) (V.obj a)).deg 0 0
  slide_closed a : (D.Hom (U.obj a) (V.obj a)).d (slide a) = 0
  homotopy_deg a b q (f : (C.Hom a b).V) :
    f ∈ (C.Hom a b).deg 0 q → homotopy a b f ∈ (D.Hom (U.obj a) (V.obj b)).deg (-1) q
  homotopy_id a : homotopy a a (C.id a) = 0
  homotopy_boundary a b (f : (C.Hom a b).V) :
    (D.Hom (U.obj a) (V.obj b)).d (homotopy a b f) =
      D.compL (U.obj a) (V.obj a) (V.obj b) ((V.map a b).f f) (slide a) -
        D.compL (U.obj a) (U.obj b) (V.obj b) (slide b) ((U.map a b).f f)

variable {U V : DGFunctor C D} (p : SignedMoviePrefix U V) (hC : C.IsLinear)

private def movieSeed : (normalizedTower U V hC).Tot
  | 0 => p.slide
  | 1 => fun b a => p.homotopy a b
  | _ + 2 => 0

private theorem movieSeed_degree {n : ℕ} (hn : n < 2) :
    movieSeed p hC n ∈ (normalizedTower U V hC).deg n (0 - (n : ℤ)) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨fun a _ => p.slide_deg a, fun _ _ => Submodule.mem_top⟩
  · refine ⟨fun b _ a f q hq => ?_, fun b _ => ⟨p.homotopy_id b, fun _ _ => Submodule.mem_top⟩⟩
    change p.homotopy a b f ∈ (D.Hom (U.obj a) (V.obj b)).deg (0 - (1 : ℤ)) (0 + q)
    simpa only [zero_sub, zero_add] using p.homotopy_deg a b q f hq

private theorem movieSeed_closed {n : ℕ} (hn : n < 2) :
    (normalizedTower U V hC).D (movieSeed p hC) n = 0 := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · rw [Tower.D_zero]
    exact funext p.slide_closed
  · rw [Tower.D_succ]
    funext b a
    refine LinearMap.ext fun f => ?_
    change (Tower.sign 1 : k) • (D.Hom (U.obj a) (V.obj b)).d (p.homotopy a b f) +
      (D.compL (U.obj a) (V.obj a) (V.obj b) ((V.map a b).f f) (p.slide a) +
        -D.compL (U.obj a) (U.obj b) (V.obj b) (p.slide b) ((U.map a b).f f)) = 0
    rw [show (Tower.sign 1 : k) = -1 by norm_num [Tower.sign], neg_smul, one_smul,
      p.homotopy_boundary, sub_eq_add_neg, neg_add_cancel]

/-- Extend the signed movie prefix as a single normalized cocycle before
choosing an exterior (F l.1346–1354, 1384–1394). -/
theorem SignedMoviePrefix.exists_normalized_cocycle (hC : C.IsLinear)
    (R : QTransferData U V) :
    ∃ φ ∈ (normalizedTower U V hC).totDeg 0, (normalizedTower U V hC).D φ = 0 ∧
      (∀ a, φ 0 a = p.slide a) ∧ ∀ a b, φ 1 b a = p.homotopy a b := by
  exact (normalized_transfer_extension U V hC R (m := 2)
    (by decide) (movieSeed p hC) (fun _ hn => movieSeed_degree p hC hn)
    (fun _ hn => movieSeed_closed p hC hn)).imp fun _ h =>
      ⟨h.1, h.2.1, fun a => congrFun (h.2.2 0 (by decide)) a,
        fun a b => congrFun (congrFun (h.2.2 1 (by decide)) b) a⟩

/-- Agreement of the projected object maps identifies two normalized slides
in the completed transformation cohomology (F l.1334–1354, 1355–1361). -/
theorem normalized_classOf_eq_of_project_eq (hC : C.IsLinear)
    (R : QTransferData U V) (φ ψ : (normalizedTower U V hC).cycles 0)
    (hp : ∀ a, (R.retract a a).project.f (φ.val 0 a) =
      (R.retract a a).project.f (ψ.val 0 a)) :
    (normalizedTower U V hC).classOf φ = (normalizedTower U V hC).classOf ψ := by
  refine ((normalizedTower U V hC).classOf_eq_iff φ ψ).mpr
    (normalized_exists_primitive_of_project_zero U V hC R
      (sub_mem φ.property.1 ψ.property.1) ?_ ?_)
  · simp only [map_sub, LinearMap.mem_ker.mp φ.property.2,
      LinearMap.mem_ker.mp ψ.property.2, sub_self]
  · exact fun a => (map_sub (R.retract a a).project.f (φ.val 0 a) (ψ.val 0 a)).trans
      (sub_eq_zero.mpr (hp a))

set_option maxHeartbeats 600000 in
-- The zero and one columns have different dependent arrow types.
/-- Extend an assigned signed movie prefix through every normalized bar length.
The object component acts by postcomposition with the slide, and the
one-arrow component by postcomposition with the negative movie homotopy.
The comparison acts on the stated exterior Hom (F l.1346–1354, 2590–2595). -/
theorem SignedMoviePrefix.exists_coherent (hC : C.IsLinear)
    (R : QTransferData U V) (z : D.Obj) :
    ∃ T : BarHigher.Operations (exteriorHom U z) (exteriorHom V z),
      BarHigher.DegreeZero T ∧ BarHigher.Normalized T ∧
      (∀ a x, T 0 a x = D.compL z (U.obj a) (V.obj a) (p.slide a) x) ∧
      (∀ a b (f : (C.Hom a b).V) (x : (D.Hom z (U.obj a)).V),
        T 1 b (barGen C (exteriorHom U z).obj b a f x) =
          -D.compL z (U.obj a) (V.obj b) (p.homotopy a b f) x) ∧
      ∀ a, ∃ G : CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
          (BarHigher.leftData (exteriorHom V z) a),
        G.chainMap.f = BarHigher.realize T a := by
  obtain ⟨φ, hφ, hD, h₀, h₁⟩ := p.exists_normalized_cocycle hC R
  have hd : φ ∈ (tower U V hC).totDeg 0 := fun n => (hφ n).1
  refine ⟨operations U V hC z φ, operations_degree U V hC z hd,
    operations_normalized U V hC z (fun n => (hφ n).2), ?_, ?_, ?_⟩
  · intro a x
    rw [operations_zero, h₀]
  · intro a b f x
    change (liftSign 1 : k) • eval U V hC z b 1 b (φ 1 b)
        (barGen C (exteriorHom U z).obj b a f x) = _
    erw [eval_succ_gen U V hC z b 0 b a, h₁ a b]
    change (liftSign 1 : k) • D.compL z (U.obj a) (V.obj b) (p.homotopy a b f) x = _
    have hsign : (liftSign 1 : k) = -1 := by norm_num [liftSign, Tower.sign]
    rw [hsign, neg_one_smul]
  · exact fun a => ⟨coherentOfCocycle U V hC z φ hd hD a, coherentOfCocycle_f U V hC z φ hd hD a⟩

end ExoticS4.Strict.EndpointBar
