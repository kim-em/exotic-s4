/-
Paper X, Sections 8–9: relative estimates on tested filtrations.
-/
module

public import ExoticS4.Lib.Homological.Filtration

/-!
# Relative graph and counit estimates

All bounds in this file quantify over **every** connective test module. A filtration of
an underlying complex does not provide a relative bound. The hypotheses below supply
filtrations after testing, retaining the module action (X l.5366–5393, 5837–5839).

The construction of those filtrations is a separate geometric obligation. This file proves
their consequences and the arithmetic in (8.2); it does not construct graph categories.
-/

@[expose] public section

namespace ExoticS4.Handles

variable {k : Type} [Field k] {C : DGCat k}

/-- The numerical estimate (8.2), X l.5366–5374. Each mark costs at most one bar slot. -/
theorem graph_degree {p n b : ℕ} (hb : b ≤ p) :
    (n : ℤ) - p ≤ (n : ℤ) - b := by omega

/-- A positive graph term has bound at least one (Corollary 8.4, X l.5391–5393). -/
theorem positive_degree {p n : ℕ} (hp : 0 < p) (hn : 2 * p ≤ n) :
    (1 : ℤ) ≤ (n : ℤ) - p := by omega

/-- The unique positive index potentially contributing in degree one is `(1, 2)`
(Theorem 8.5(3), X l.5587–5595). -/
theorem nonexceptional_degree {p n : ℕ} (hp : 0 < p) (hn : 2 * p ≤ n)
    (he : p ≠ 1 ∨ n ≠ 2) : (2 : ℤ) ≤ (n : ℤ) - p := by omega

/-- The normalized counit layer loses `s` degrees; `s` entries of `d` each contribute
one (Lemma 9.1, Proposition 9.2; X l.5758–5759, 5835–5838). -/
theorem counit_degree {s d : ℕ} (hd : s ≤ d) : (0 : ℤ) ≤ (d : ℤ) - s := by omega

/-- Passing a relative bound through an exhaustive filtration of each tested complex.
This is the module-action-preserving form of the last paragraph of Proposition 9.2
(X l.5830–5839) and of Proposition 9.3 (X l.6003–6009). -/
theorem left_bound_of_filtered {L : C.LeftModule} {layer : ℕ → C.LeftModule} {d : ℤ}
    (hfil : ∀ T : C.RightModule, T.CohGE 0 →
      GComplex.Filtered (DGCat.barTensor T L) (fun s => DGCat.barTensor T (layer s)))
    (hl : ∀ s, (layer s).HasRelativeBound d) : L.HasRelativeBound d :=
  fun T hT => (hfil T hT).cohGE (fun s => hl s T hT)

/-- The corresponding right-module assertion; neither side is inferred from the other. -/
theorem right_bound_of_filtered {M : C.RightModule} {layer : ℕ → C.RightModule} {d : ℤ}
    (hfil : ∀ T : C.LeftModule, T.CohGE 0 →
      GComplex.Filtered (DGCat.barTensor M T) (fun s => DGCat.barTensor (layer s) T))
    (hl : ∀ s, (layer s).HasRelativeBound d) : M.HasRelativeBound d :=
  fun T hT => (hfil T hT).cohGE (fun s => hl s T hT)

/-- Proposition 8.3 followed by (8.2), as a relative statement: retain an arbitrary test
module throughout both exhaustive filtrations (X l.5375–5387). -/
theorem left_bound_of_doubleFiltered {L : C.LeftModule}
    {layer : ℕ → ℕ → C.LeftModule} {d : ℤ}
    (hfil : ∀ T : C.RightModule, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor T L)
        (fun p n => DGCat.barTensor T (layer p n)))
    (hl : ∀ p n, (layer p n).HasRelativeBound d) : L.HasRelativeBound d :=
  fun T hT => (hfil T hT).cohGE (fun p n => hl p n T hT)

/-- Right-module version of the double-filtration estimate (radial reflection must supply
this tested filtration separately, X l.5172–5173). -/
theorem right_bound_of_doubleFiltered {M : C.RightModule}
    {layer : ℕ → ℕ → C.RightModule} {d : ℤ}
    (hfil : ∀ T : C.LeftModule, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor M T)
        (fun p n => DGCat.barTensor (layer p n) T))
    (hl : ∀ p n, (layer p n).HasRelativeBound d) : M.HasRelativeBound d :=
  fun T hT => (hfil T hT).cohGE (fun p n => hl p n T hT)

/-- Corollary 8.4's positive double filtration (X l.5388–5405). Reindexing by
`(p + 1, 2 * (p + 1) + n)` includes exactly the possible positive indices. -/
theorem positive_left_bound {L : C.LeftModule} {layer : ℕ → ℕ → C.LeftModule}
    (hfil : ∀ T : C.RightModule, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor T L)
        (fun p n => DGCat.barTensor T (layer (p + 1) (2 * (p + 1) + n))))
    (hl : ∀ p n, (layer p n).HasRelativeBound ((n : ℤ) - p)) :
    L.HasRelativeBound 1 :=
  left_bound_of_doubleFiltered hfil (fun p n T hT =>
    (hl (p + 1) (2 * (p + 1) + n) T hT).mono
      (positive_degree (by omega) (by omega)))

/-- Both-sided positive graph estimate, X l.5533–5539. -/
theorem positive_right_bound {M : C.RightModule} {layer : ℕ → ℕ → C.RightModule}
    (hfil : ∀ T : C.LeftModule, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor M T)
        (fun p n => DGCat.barTensor (layer (p + 1) (2 * (p + 1) + n)) T))
    (hl : ∀ p n, (layer p n).HasRelativeBound ((n : ℤ) - p)) :
    M.HasRelativeBound 1 :=
  right_bound_of_doubleFiltered hfil (fun p n T hT =>
    (hl (p + 1) (2 * (p + 1) + n) T hT).mono
      (positive_degree (by omega) (by omega)))

end ExoticS4.Handles
