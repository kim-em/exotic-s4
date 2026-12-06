import ExoticS4.Paper.Polygon
import ExoticS4.Paper.Manifold.PolygonWords
import ExoticS4.Lib.Homological.DGCat.BarBalance
import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
import ExoticS4.Spikes.AnnularFiberSign

/-! # Signs at the final two cap maps

X 1770–1778, 4294–4302, 6377–6383, 8096–8127, 8156–8180.
-/

noncomputable section

namespace ExoticS4.Spikes.DetectionSigns

/-- The last linear independence argument allows a different unit for each
marked filling, including a sign to the power of the number of pairs
(X 8156–8180). The right scalar map must still be injective. -/
theorem detection_with_units {k ι V W A : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup A] [Module k A] (L : V →ₗ[k] W) (R : A →ₗ[k] W)
    (inj : Function.Injective R) (c : ι → V) (a : ι → A)
    (ha : LinearIndependent k a) (u : ι → kˣ)
    (mark : ∀ j, L (c j) = R (u j • a j)) : LinearIndependent k c :=
  linearIndependent_of_detection L R inj c _ (ha.units_smul u) mark

open DGCat

/-- If the *same* seam volume fixes the polygon class and negates the page
vacuum, their length-zero pairing in the actual derived bar vanishes.
The field excludes characteristic two (X 6377–6383, 8126–8127, 8143–8155). -/
theorem opposite_volume_pair_zero {k : Type} [Field k] [NeZero (2 : k)] {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).H) (u : (C.Hom c c).H) (x : (L.obj c).H)
    (hm : (M.act c c).mapH₂ m u = m) (hx : (L.act c c).mapH₂ u x = -x) :
    (barPair M L c).mapH₂ m x = 0 :=
  let y := (barPair M L c).mapH₂ m x
  have h : -y = y := by simpa only [hm, hx, map_neg] using barPair_balance M L m u x
  have hh : (2 : k) • y = 0 :=
    (two_smul k y).trans ((congrArg (· + y) h.symm).trans (neg_add_cancel y))
  (smul_eq_zero.mp hh).resolve_left (NeZero.ne _)

open Handles.MatchedArcs KnotBar

/-- Check C10's multiplicities against the directed circuits, the match
table and the slot table independently. The changes at sections 8 and 9
of polygon 1 contribute no sheet (X 658–671, 6516–6523). -/
theorem polygon_volume_counts (j : Fin 4) :
    let strips := (polygonPassages j).countP fun
      | .strip _ _ => true
      | .midpoint _ => false
    strips = (Finset.univ.filter (fun e => matchPolygon e = j)).card ∧
      strips = (Finset.univ.filter (fun e => Handles.MatchedArcs.slotPolygon e = j)).card := by
  decide +revert

/-- With the same squared trace at each matched placement, the quotient in
(10.1) of the eleven strip readings by the eleven slot readings is exactly
one, before projecting to a sector (X 6498–6523). -/
theorem matched_volume_ratio {A : Type*} [CommGroup A] (t : Fin 4 → A) :
    (∏ e : Fin 11, t (matchPolygon e)) / (∏ e : Fin 11, t (Handles.MatchedArcs.slotPolygon e)) =
      1 := by
  apply div_eq_one.mpr
  simp [Fin.prod_univ_succ, matchPolygon, Handles.MatchedArcs.slotPolygon]
  ac_rfl

/-- Test a candidate page vacuum against C10 itself. The signed sector
projection of the actual polygon scalar gives its volume eigenvalue.
An opposite page reading annihilates the whole scalar image in the final
bar complex (X 6498–6523, 8096–8127, 8132–8155). -/
theorem polygon_pair_zero_of_negative_volume {k : Type} [Field k] [CharZero k]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S)
    (x : (M.Kf.obj M.ptf).H)
    (hx : (M.Kf.act M.ptf M.ptf).mapH₂ (M.volumeClass M.ptf) x = -x) (a : M.Af) :
    (barPair M.Nf M.Kf M.ptf).mapH₂ (M.scal a) x = 0 :=
  have h := (M.sectors.right_projector_eq_zero_iff M.volumeClass M.sectors_readsVolume
    (by norm_num) false M.ptf (M.scal a)).2 (M.thm_10_6_positive a)
  let y := (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal a) (M.volumeClass M.ptf)
  have hp : (2 : k)⁻¹ • (M.scal a + -y) = 0 := h
  have fixed : y = M.scal a := (add_neg_eq_zero.mp
    ((smul_eq_zero.mp hp).resolve_left (inv_ne_zero two_ne_zero))).symm
  opposite_volume_pair_zero M.Nf M.Kf M.ptf (M.scal a) _ x fixed hx

open CategoryTheory Gl2 Gl2.Tangle Gl2.Tangle.MovieTool

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  (P : Pigments R)

local notation "closed" => BentMorse.closedCurl (k := k) (P := P) true

private theorem adm_closed (W : Web Empty Bool) (σ : Bool → Bool) :
    W.Adm σ ↔ ∀ i, σ (W.next i) = σ i := by simp [Web.Adm, Set.mem_range]

private theorem lower_adm (σ : Bool → Bool) :
    ((closed).X.X false).web.Adm σ ↔ σ false = σ true :=
  (adm_closed _ σ).trans (show (∀ i, σ (Equiv.swap false true i) = σ i) ↔ _ by
    simp [Bool.forall_bool, eq_comm])

private theorem upper_adm (σ : Bool → Bool) : ((closed).X.X true).web.Adm σ :=
  (adm_closed _ σ).mpr fun i => by cases i <;> rfl

/-- Euler trace of the identity on the standard closed positive two-braid.
For each resolution take the diagonal of its web identity (`FoamCat.id_val`),
with the homological sign of the term (X 1766–1778, 3934–3938). -/
def closedBraidTrace : R :=
  ∑ b : Bool, ∑ σ : ((closed).X.X b).E → Bool,
    ((Int.negOnePow ((closed).deg b) : ℤ) : R) *
      ((closed).X.X b).web.proj σ σ

private theorem sum_states {A : Type} [AddCommMonoid A] (f : (Bool → Bool) → A) :
    ∑ σ, f σ = ∑ a : Bool, ∑ b : Bool, f ((Equiv.boolArrowEquivProd Bool).symm (a, b)) :=
  ((Equiv.boolArrowEquivProd Bool).symm.sum_comp f).symm.trans (Fintype.sum_prod_type _)

/-- The two resolved terms of the curled unknot contribute four and minus
two to the trace over the foam coefficient ring (X 1775–1778). -/
theorem closedBraidTrace_eq : closedBraidTrace (k := k) P = 2 := by
  rw [closedBraidTrace, Fintype.sum_bool]
  change (∑ σ : Bool → Bool, ((Int.negOnePow 0 : ℤ) : R) *
      ((closed).X.X true).web.proj σ σ) +
    (∑ σ : Bool → Bool, ((Int.negOnePow (-1) : ℤ) : R) *
      ((closed).X.X false).web.proj σ σ) = 2
  have top (σ : Bool → Bool) : ((closed).X.X true).web.proj σ σ = (1 : R) :=
    (Web.proj_apply_self _ _).trans (Web.chi_pos (upper_adm (k := k) P σ))
  have bot (σ : Bool → Bool) : ((closed).X.X false).web.proj σ σ =
      (if σ false = σ true then 1 else 0 : R) :=
    (Web.proj_apply_self _ _).trans (by simp only [Web.chi, lower_adm (k := k) P σ])
  norm_num [sum_states, Fintype.sum_bool, top, bot, Equiv.boolArrowEquivProd]

/-- The closed braid in the disk distinguishes the two proposed core
exchanges. A trace-preserving placement in the unshifted fiber must pass
this test (X 1770–1778, 3934–3938, 4294–4302). -/
theorem closed_braid_selects_flip [Algebra ℚ R] [CharZero R] :
    closedBraidTrace (k := k) P = algebraMap ℚ R Annular.FiberSign.flip.trace ∧
      closedBraidTrace (k := k) P ≠
        algebraMap ℚ R
          ((Annular.FiberSign.windingSign 1 1 : ℤ) • Annular.FiberSign.flip).trace := by
  norm_num [closedBraidTrace_eq, Annular.FiberSign.flip, Annular.FiberSign.windingSign,
    Matrix.trace, Matrix.diag, Fin.sum_univ_succ, map_ofNat]

end ExoticS4.Spikes.DetectionSigns
