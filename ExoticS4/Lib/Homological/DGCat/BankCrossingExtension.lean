module

public import ExoticS4.Lib.Homological.DGCat.BankReading
public import ExoticS4.Lib.Homological.DeformationRetract

/-!
# Extending the first two readings across the length-two boundary

Given the placed length-zero pairs and the signed length-one homotopy, the
first further equation in F 569–574 is on a two-letter string. If the
placement of its faces vanishes after projecting to a deformation retract
of the target, the retract homotopy provides its filler simultaneously for
all strings, including nonclosed letters. Its value on the length-three
face is zero by cancellation of successive bar faces.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
  (D : GComplex k)

local notation "B" n => barLayer M L n
local notation "δ" n => barOuter M L n

/-- The actual pair placement and the one-letter reading, with the signed
chain equation up to that length (F 561–574). -/
structure FirstBankReading where
  /-- The gluing of an unsuspended pair at its common band (F 561–565). -/
  pair : GComplex.Hom (B 0) D
  /-- The chain assigned to one suspended arrow between the banks (F 569–574). -/
  crossing : (B 1).V →ₗ[k] D.V
  degree : ∀ h q, (B 1).deg h q ≤ (D.deg h q).comap crossing
  boundary : ∀ x, D.d (crossing x) = crossing ((B 1).d x) + pair.f ((δ 0) x)

namespace FirstBankReading

variable {M L D} (r : FirstBankReading M L D) {E : GComplex k}
  (p : GComplex.DeformationRetract D E)

/-- The signed sum of the three faces of a two-letter string, placed
using the prescribed one-letter reading (F 569–574). -/
def faces : (B 2).V →ₗ[k] D.V := r.crossing ∘ₗ δ 1

/-- The remaining face sum anticommutes with the internal differential,
even for nonclosed letters (F 569–574). -/
theorem faces_d (x : (B 2).V) : D.d (r.faces x) = -r.faces ((B 2).d x) := by
  simp only [faces, LinearMap.comp_apply, r.boundary, barOuter_anti, barOuter_sq, map_neg,
    map_zero, add_zero]

/-- Preserve the prescribed two readings, fill length two with the target
homotopy, and set longer components to zero (F 569–574). -/
def layer : (n : ℕ) → (B n).V →ₗ[k] D.V
  | 0 => r.pair.f
  | 1 => r.crossing
  | 2 => p.homotopy ∘ₗ r.faces
  | _ + 3 => 0

/-- Evaluation of the extension on the two-coefficient tensor of a fixed
length and band (F 561–574). -/
def placement : BankEvaluation M L D :=
  fun n a => (layerGen M (barT L n) a).compr₂ (r.layer p n)

theorem total_incl (n : ℕ) (x : (B n).V) :
    (r.placement p).total (barLayerIncl M L n x) = r.layer p n x :=
  LinearMap.congr_fun (layerW_ext (M := M) (W := barT L n)
    (f := (r.placement p).total ∘ₗ barLayerIncl M L n) (g := r.layer p n)
    (fun a m t => (r.placement p).total_gen n a m t)) x

private theorem fill_d (projected : ∀ x, p.project.f (r.faces x) = 0) (x : (B 2).V) :
    D.d (p.homotopy (r.faces x)) = p.homotopy (r.faces ((B 2).d x)) + r.faces x := by
  have h := p.contract (r.faces x)
  rw [r.faces_d, map_neg, projected, map_zero, sub_zero, ← sub_eq_add_neg] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem layer_degree (n : ℕ) (h q : ℤ) {x : (B n).V} (hx : x ∈ (B n).deg h q) :
    r.layer p n x ∈ D.deg h q := by
  match n with
  | 0 => exact r.pair.deg_le h q hx
  | 1 => exact r.degree h q hx
  | 2 =>
    simpa only [layer, faces, LinearMap.comp_apply, add_sub_cancel_right] using
      p.homotopy_deg (h := h + 1) (q := q) (r.degree (h + 1) q (barOuter_deg M L 1 h q x hx))
  | _ + 3 => exact zero_mem _

private theorem boundary_incl (projected : ∀ x, p.project.f (r.faces x) = 0)
    (n : ℕ) (x : (B n).V) :
    (r.placement p).total ((barTensor M L).d (barLayerIncl M L n x)) = D.d (r.layer p n x) := by
  match n with
  | 0 =>
    exact (congrArg (r.placement p).total (barTensor_d_layerIncl_zero M L x)).trans
      ((r.total_incl p 0 _).trans (r.pair.comm_apply x))
  | 1 =>
    simpa only [barTensor_d_layerIncl_succ, map_add, total_incl, layer] using
      (r.boundary x).symm
  | 2 =>
    simpa only [barTensor_d_layerIncl_succ, map_add, total_incl, layer,
      LinearMap.comp_apply, faces] using (r.fill_d p projected x).symm
  | 3 =>
    simp only [barTensor_d_layerIncl_succ, map_add, total_incl, layer,
      LinearMap.comp_apply, faces, barOuter_sq, LinearMap.zero_apply, map_zero, add_zero]
  | _ + 4 =>
    simp only [barTensor_d_layerIncl_succ, map_add, total_incl, layer,
      LinearMap.zero_apply, map_zero, add_zero]

/-- Projected cancellation at length two suffices to extend the fixed
length-zero and length-one readings to a chain map on every signed word
(F 569–576). Closure of the individual letters is unnecessary. -/
theorem compatible (projected : ∀ x, p.project.f (r.faces x) = 0) :
    (r.placement p).Compatible where
  degree n a h q i j m t hm ht := r.layer_degree p n h q
    (layerGen_mem M (barT L n) a hm ht (by omega) (by omega))
  boundary w := r.boundary_incl p projected w.length _

end FirstBankReading
end ExoticS4.DGCat
