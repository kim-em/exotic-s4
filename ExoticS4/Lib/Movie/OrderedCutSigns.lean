/- The sign of the bank enumeration across ordered cuts (F l.203–206 and 692–706). -/
module

public import ExoticS4.Lib.Movie.OrderedCutCylinder
public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.SignedInputs

/-!
# Bank order across an intervening cylinder

A changing-cut cylinder that contains no labelled balls keeps the same
positive-then-negative enumeration. Hence the two signed length-zero
readings have the same input permutation coefficient.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.OrderedCutCylinder

open Metric Set

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {lower upper : Cut X}

/-- Across a ball-free intervening strip the same centers have positive cut
height. Transversality excludes a center on the lower cut (F l.692–701). -/
theorem bankPosition_eq (F : Filling H X o c) (hl : F.TransverseAt lower)
    (hp : upper.bank .pos ⊆ lower.bank .pos)
    (hclear : ∀ i, F.chart i 0 ∉ between lower upper) :
    F.bankPosition lower = F.bankPosition upper := by
  have hpos (i : Fin F.n) : 0 < lower.f (F.chart i 0) ↔ 0 < upper.f (F.chart i 0) :=
    ⟨fun h => lt_of_not_ge fun h' => hclear i ⟨h.le, h'⟩,
      fun h => lt_of_le_of_ne (hp h.le) fun he =>
        Set.disjoint_left.mp (hl.balls_clear i) ⟨0, mem_closedBall_self zero_le_one, rfl⟩ he.symm⟩
  exact funext fun i => by simp only [Filling.bankPosition, hpos i]

/-- The two cuts induce the same permutation of the actual input charts
(F l.203–206 and 692–701). -/
theorem bankOrder_eq (F : Filling H X o c) (hl : F.TransverseAt lower)
    (hp : upper.bank .pos ⊆ lower.bank .pos)
    (hclear : ∀ i, F.chart i 0 ∉ between lower upper) :
    (F.bankOrder lower).val = (F.bankOrder upper).val := by
  let low := (F.bankOrder lower).val
  let high := (F.bankOrder upper).val
  have hHigh : StrictMono (F.bankPosition lower ∘ high) :=
    (bankPosition_eq F hl hp hclear).symm ▸ (F.bankOrder upper).property
  let e := low.trans high.symm
  have hIncreasing : StrictMono e := fun i j hij =>
    hHigh.lt_iff_lt.mp (by simpa [e] using (F.bankOrder lower).property hij)
  exact Equiv.ext fun i => by
    simpa [e, low, high] using congrArg high (show e i = i from hIncreasing.apply_eq)

/-- The Koszul coefficient of every tuple of homogeneous label degrees is
unchanged across the ball-free strip (F l.203–206 and 692–706). -/
theorem bankSign_eq (F : Filling H X o c) (hl : F.TransverseAt lower)
    (hp : upper.bank .pos ⊆ lower.bank .pos)
    (hclear : ∀ i, F.chart i 0 ∉ between lower upper) (degree : Fin F.n → ℤ) :
    Lasagna.SignedInputs.sign degree (Equiv.refl _) (F.bankOrder lower).val =
      Lasagna.SignedInputs.sign degree (Equiv.refl _) (F.bankOrder upper).val :=
  congrArg (Lasagna.SignedInputs.sign degree (Equiv.refl _)) (bankOrder_eq F hl hp hclear)

section SignedPairing

variable {k : Type} [Field k] {L : LasagnaTheory k} {T : ThomModel}
  {lowerFace : FaceTheory k o lower T} {upperFace : FaceTheory k o upper T}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- A marked comparison of the unweighted length-zero representatives for
homogeneous labels suffices to compare the signed readings of arbitrary
labels across the ball-free strip (F l.199–209 and 692–706). -/
theorem signedPair_eq (F : Filling L.algebra.H X o (SurfaceData.empty X))
    (hl : F.TransverseAt lower) (hu : F.TransverseAt upper)
    (hp : upper.bank .pos ⊆ lower.bank .pos)
    (hclear : ∀ i, F.chart i 0 ∉ between lower upper)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (lowCaps : MarkedCutCaps k L lowerFace) (highCaps : MarkedCutCaps k L upperFace)
    (low : (DGCat.barTensor lowCaps.pos lowCaps.neg).H →ₗ[k] V)
    (high : (DGCat.barTensor highCaps.pos highCaps.neg).H →ₗ[k] V)
    (compare : ∀ (degree : Fin F.n → ℤ)
      (label : ∀ i, L.algebra.grade (F.link i) (degree i)),
      low (lowCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨hl.balls_clear, hl.sheet_transverse⟩ lift) =
      high (highCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨hu.balls_clear, hu.sheet_transverse⟩ lift)) :
    low (lowCaps.pair F hl lift) = high (highCaps.pair F hu lift) := by
  classical
  simp only [MarkedCutCaps.pair, MarkedCutCaps.pairByHomologicalDegree, map_sum]
  apply Finset.sum_congr rfl
  intro degree _
  simp only [MarkedCutCaps.pairInOriginalOrder, map_smul]
  exact congrArg₂ (· • ·) (congrArg (fun s : ℤˣ => ((s : ℤ) : k))
    (bankSign_eq F hl hp hclear degree)) (compare degree _)

end SignedPairing

end ExoticS4.Movie.OrderedCutCylinder
