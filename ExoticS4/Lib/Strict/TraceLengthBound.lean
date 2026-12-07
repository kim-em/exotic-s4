/-
Homological upper bounds for the normalized cyclic length filtration.
X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.TraceComplex
public import ExoticS4.Lib.Homological.Cohomology

/-!
# The upper bound on a cyclic bar

A cycle has finite length support. Its top occupied length is closed for the
internal differential because the cyclic boundary decreases length. A primitive
for that component reduces the support after taking its full differential.
This applies to ordinary and twisted coefficients with the same convention.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat DirectSum

variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

private theorem incl_apply_same (n : ℕ) (x : Layer P n) :
    (show Chains P from GComplex.sumIncl (layerComplex P) n x) n = x := by
  exact (congrArg (fun z : Chains P => z n) (lof_dec_irrel (N := Layer P) _ instDecidableEqNat n x))
    |>.trans (DirectSum.lof_apply k n x)

private theorem incl_apply_ne {m n : ℕ} (hne : m ≠ n) (x : Layer P m) :
    (show Chains P from GComplex.sumIncl (layerComplex P) m x) n = 0 := by
  exact (congrArg (fun z : Chains P => z n) (lof_dec_irrel (N := Layer P) _ instDecidableEqNat m x))
    |>.trans (DFinsupp.single_eq_of_ne hne.symm)

private theorem boundary_apply (i : ℕ) (x : Chains P) :
    (boundary P x) i = boundaryLayer P i (x (i + 1)) := by
  refine LinearMap.congr_fun (show
    (component k ℕ (Layer P) i).comp (boundary P) =
      (boundaryLayer P i).comp (component k ℕ (Layer P) (i + 1)) from ?_) x
  apply GComplex.sum_ext (A := layerComplex P)
  intro n y
  change (boundary P (GComplex.sumIncl (layerComplex P) n y)) i =
    boundaryLayer P i ((show Chains P from GComplex.sumIncl (layerComplex P) n y) (i + 1))
  cases n with
  | zero =>
    rw [boundary_incl_zero, incl_apply_ne P (Nat.succ_ne_zero i).symm, map_zero]
    rfl
  | succ n =>
    by_cases hn : n = i
    · subst n
      rw [boundary_incl_succ, incl_apply_same, incl_apply_same]
    · rw [boundary_incl_succ, incl_apply_ne P hn, incl_apply_ne P (by omega), map_zero]

/-- The total differential at length `i` only uses lengths `i` and `i+1`. -/
theorem d_apply_length (i : ℕ) (x : Chains P) :
    (show Chains P from (complex P).d x) i =
      (show Layer P i from (layerComplex P i).d (x i)) + boundaryLayer P i (x (i + 1)) := by
  change ((internalD P + boundary P) x) i = _
  rw [LinearMap.add_apply, DFinsupp.add_apply, boundary_apply, ← internalComplex_d]
  rfl

private theorem deg_apply_length {h q : ℤ} {x : Chains P}
    (hx : x ∈ (complex P).deg h q) (i : ℕ) :
    x i ∈ (layerComplex P i).deg h q := by
  refine (GComplex.sum_deg_le (A := layerComplex P)
    (S := ((layerComplex P i).deg h q).comap (component k ℕ (Layer P) i)) ?_) hx
  intro n y hy
  change (show Chains P from GComplex.sumIncl (layerComplex P) n y) i ∈ (layerComplex P i).deg h q
  by_cases hn : n = i
  · subst n
    simpa only [incl_apply_same] using hy
  · rw [incl_apply_ne P hn]
    exact zero_mem _

/-- Every normalized trace chain has finite length support. -/
theorem exists_cutoff (x : Chains P) : ∃ n : ℕ, ∀ i, n ≤ i → x i = 0 := by
  classical
  exact ⟨x.support.sup id + 1, fun i hi => DFinsupp.notMem_support_iff.mp fun hi' =>
    (Nat.not_succ_le_self i) (hi.trans' (Nat.succ_le_succ (Finset.le_sup (f := id) hi')))⟩

private theorem layer_primitive {h q : ℤ} {n : ℕ}
    (bound : (layerComplex P n).Hdeg h q = ⊥)
    {x : (layerComplex P n).V} (hx : x ∈ (layerComplex P n).deg h q)
    (hd : (layerComplex P n).d x = 0) :
    ∃ y ∈ (layerComplex P n).deg (h - 1) q, (layerComplex P n).d y = x := by
  let L := layerComplex P n
  have hξ : L.cls x hd ∈ L.Hdeg h q := L.cls_mem_Hdeg hd hx
  rw [bound, Submodule.mem_bot] at hξ
  obtain ⟨y, hy⟩ := (L.cls_eq_zero_iff_exists x hd).mp hξ
  exact L.exists_primitive_of_mem_deg hx y hy

private theorem cycle_bounds_of_cutoff {h q : ℤ}
    (layer_bound : ∀ n, (layerComplex P n).Hdeg h q = ⊥)
    (cutoff : ℕ) (x : (complex P).V) (hx : x ∈ (complex P).deg h q)
    (hc : (complex P).d x = 0) (hs : ∀ i, cutoff ≤ i → (show Chains P from x) i = 0) :
    ∃ y : (complex P).V, (complex P).d y = x := by
  induction cutoff generalizing x with
  | zero =>
    have hzero : x = 0 := DFinsupp.ext (fun i => hs i (Nat.zero_le i))
    exact ⟨0, (map_zero _).trans hzero.symm⟩
  | succ n ih =>
    have ht : (layerComplex P n).d ((show Chains P from x) n) = 0 := by
      have htop := congrArg (fun z : Chains P => z n) hc
      rw [d_apply_length, hs (n + 1) le_rfl, map_zero, add_zero] at htop
      exact htop
    obtain ⟨y, hy, hdy⟩ := layer_primitive P (layer_bound n) (deg_apply_length P hx n) ht
    let lift : (complex P).V := GComplex.sumIncl (layerComplex P) n y
    let remainder : (complex P).V := x - (complex P).d lift
    have hdmem : (complex P).d lift ∈ (complex P).deg h q := by
      simpa only [sub_add_cancel] using
        (complex P).d_deg (h - 1) q lift (GComplex.sumIncl_mem (layerComplex P) n hy)
    have hclosed : (complex P).d remainder = 0 := by
      change (complex P).d (x - (complex P).d lift) = 0
      rw [map_sub, hc, GComplex.d_d, sub_zero]
    have hshort : ∀ i, n ≤ i → (show Chains P from remainder) i = 0 := by
      intro i hi
      change (show Chains P from x) i - (show Chains P from (complex P).d lift) i = 0
      have hnext : (show Chains P from lift) (i + 1) = 0 := incl_apply_ne P (by omega) y
      rw [d_apply_length, hnext, map_zero, add_zero]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have hhere : (show Chains P from lift) n = y := incl_apply_same P n y
        rw [hhere, hdy, sub_self]
      · have hhere : (show Chains P from lift) i = 0 := incl_apply_ne P hlt.ne y
        rw [hhere, map_zero, hs i hlt, sub_self]
    obtain ⟨z, hz⟩ := ih remainder (sub_mem hx hdmem) hclosed hshort
    exact ⟨z + lift, (map_add _ _ _).trans (hz ▸ sub_add_cancel _ _)⟩

/-- Vanishing in a single bidegree of every internal cyclic layer passes
to the full normalized trace (X 4342–4343, 5862–5864). -/
theorem hdeg_eq_bot_of_layers {h q : ℤ}
    (bound : ∀ n, (layerComplex P n).Hdeg h q = ⊥) : (complex P).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hc, hx, rfl⟩ := (complex P).exists_cls_of_mem_Hdeg hξ
  obtain ⟨n, hn⟩ := exists_cutoff P x
  exact ((complex P).cls_eq_zero_iff_exists x hc).2 (cycle_bounds_of_cutoff P bound n x hx hc hn)

/-- A uniform cohomological upper bound on the internal lengths passes to the
normalized cyclic realization, including twisted coefficients (X l.5862–5864). -/
theorem cohHLE_of_layer {upper : ℤ} (bound : ∀ n, (layerComplex P n).CohHLE upper) :
    (complex P).CohHLE upper :=
  fun h q hh => hdeg_eq_bot_of_layers P fun n => bound n h q hh

end ExoticS4.Strict.Trace
