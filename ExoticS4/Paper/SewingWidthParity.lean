module

public import ExoticS4.Lib.Gluing.ThomFootOrientation
public import ExoticS4.Lib.Homological.DGCat.WidthPairing
public import ExoticS4.Paper.SewingWidth

/-!
# The odd total-width steps of the marked sewing

X l.2223–2228, 2233–2245. Balance at each individual cut eliminates an
entire class of stages before any support calculation on the cap modules.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedInitialSewing

open DGCat Strict

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} (S : MarkedInitialSewing Y P)

/-- All eleven slots and all pants cuffs have even width, separately in
every colour. Consequently the total is even (X l.2025–2028, 2233–2235). -/
theorem two_dvd_totalWidth (a : S.localized.Obj) : 2 ∣ S.totalWidth a :=
  dvd_add (Finset.dvd_sum fun e _ => Finset.dvd_sum fun i _ =>
    (S.presentation a).1.two_dvd_width (S.slotIndex e) i)
    (Finset.dvd_sum fun j _ => Finset.dvd_sum fun e _ => Finset.dvd_sum fun i _ =>
      ((S.presentation a).2 j).two_dvd_width (P.cuffIndex j e) i)

/-- Passing from an even width bound to the next odd bound selects exactly
the same geometric tuples (X l.2223–2225). -/
theorem le_even_iff_le_succ (a : S.localized.Obj) (m : ℕ) :
    S.totalWidth a ≤ 2 * m ↔ S.totalWidth a ≤ 2 * m + 1 :=
  let ⟨n, hn⟩ := S.two_dvd_totalWidth a
  by omega

/-- At an odd total-width step the paired diagonal cofiber is acyclic for the
original cap modules. Every target tuple already belongs to the old stage, so
the counit cofiber vanishes at both ends (X l.2224–2228, 2242–2244). -/
theorem odd_widthPairing_acyclic (m : ℕ) :
    let D := S.localized.fullSubcategory (fun a => S.totalWidth a ≤ 2 * m + 1)
    let J := fullSubcategoryMap (C := S.localized) (P := fun a => S.totalWidth a ≤ 2 * m)
      (Q := fun a => S.totalWidth a ≤ 2 * m + 1) (fun _ h => h.trans (Nat.le_succ _))
    let inc := S.localized.fullInclusion (fun a => S.totalWidth a ≤ 2 * m + 1)
    (barTensor (inc.restrictRight S.pos)
      ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft (inc.restrictLeft S.neg))).Acyclic :=
  barTensor_acyclic _ _ fun b => barTensor_acyclic_right _ _ fun a =>
    (fullSubcategoryMap_diagonal_acyclic (B := S.localized)
      (P := fun x => S.totalWidth x ≤ 2 * m) (Q := fun x => S.totalWidth x ≤ 2 * m + 1)
      (fun _ h => h.trans (Nat.le_succ _))
      ⟨b.val, (S.le_even_iff_le_succ b.val m).mpr b.property⟩ a).2

/-- Only the transitions adding a positive even total width remain in the
marked bar criterion for Theorem 5.A (X l.2223–2228, 2244–2245). -/
theorem zeroIncl_quasiIso_of_even_widths
    (steps : ∀ m : ℕ, (fullBarMap S.pos S.neg
      (P := fun a => S.totalWidth a ≤ 2 * m + 1) (Q := fun a => S.totalWidth a ≤ 2 * m + 2)
      (fun _ h => h.trans (Nat.le_succ _))).QuasiIso) : S.zeroIncl.QuasiIso :=
  S.zeroIncl_quasiIso_of_widthBarMaps fun n => match Nat.even_or_odd n with
    | Or.inl ⟨m, h⟩ => (show n = 2 * m by omega) ▸
        fullBarMap_quasiIso_of_iff _ S.pos S.neg (fun a => S.le_even_iff_le_succ a m)
    | Or.inr ⟨m, h⟩ => h.symm ▸ steps m

end ExoticS4.MarkedInitialSewing
