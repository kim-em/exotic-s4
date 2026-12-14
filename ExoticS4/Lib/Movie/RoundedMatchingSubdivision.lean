/- Subdivision at the matching seam (F l.1203–1206, 1296–1300). -/
module

public import ExoticS4.Lib.Movie.RoundedMatchingComponents
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrands

/-!
# Subdivision of the flat matching round

The two half-plane arcs incident at each seam point determine the successor of
the closed web. Cutting every old arc and gluing the labelled ends again gives
the degree-zero comparison with the relative matching complex.
-/

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open CategoryTheory Equiv Gl2 Gl2.Tangle

variable {m : ℕ}

/-- With both halves marked, an upper arc is followed by the lower arc at its
odd endpoint, and a lower arc is followed by the upper arc at its even endpoint
(F l.1203–1206, 1296–1300). -/
def seamWeb (a b : Matching m) : Web Empty (Matching.Evens m ⊕ Matching.Evens m) :=
  ⟨(sumComm _ _).trans (sumCongr (Equiv.refl _) (a.evenPerm b)),
    Function.Embedding.ofIsEmpty⟩

/-- The next lower half-arc is the unique one incident at the odd endpoint of
the upper half-arc (F l.1203–1206). -/
theorem seamWeb_next_upper (a b : Matching m) (i j : Matching.Evens m) :
    (seamWeb a b).next (.inl i) = .inr j ↔ (endpoint (a.σ i.val), 0) ∈ lowerArc b j := by
  change Sum.inr (a.evenPerm b i) = Sum.inr j ↔ _
  rw [endpoint_mem_lowerArc, Sum.inr.injEq, or_iff_right (fun (h : a.σ i.val = j.val) =>
    (a.even_apply_iff i.val).mp (h.symm ▸ j.property) i.property)]
  exact ⟨fun h => (b.σ_σ (a.σ i.val)).symm.trans
      (congrArg (fun e : Matching.Evens m => b.σ e.val) h),
    fun h => Subtype.ext ((congrArg b.σ h).trans (b.σ_σ j.val))⟩

/-- The next upper half-arc is the unique one incident at the even endpoint of
the lower half-arc (F l.1203–1206). -/
theorem seamWeb_next_lower (a b : Matching m) (i j : Matching.Evens m) :
    (seamWeb a b).next (.inr i) = .inl j ↔ (endpoint i.val, 0) ∈ upperArc a j := by
  rw [endpoint_mem_upperArc, or_iff_left (show i.val ≠ a.σ j.val from fun h =>
    (a.even_apply_iff j.val).mp (h ▸ i.property) j.property)]
  exact ⟨fun h => congrArg Subtype.val (Sum.inl.inj h),
    fun h => congrArg Sum.inl (Subtype.ext h)⟩

private abbrev evenEnd : Matching.Evens m ⊕ Matching.Evens m → Matching.Evens m :=
  Sum.elim id id

private theorem sameCycle_next_evenEnd (a b : Matching m)
    (u : Matching.Evens m ⊕ Matching.Evens m) :
    (a.evenPerm b).SameCycle (evenEnd u) (evenEnd ((seamWeb a b).next u)) :=
  match u with
  | .inl i => (Perm.SameCycle.refl (a.evenPerm b) i).apply_right
  | .inr i => Perm.SameCycle.refl (a.evenPerm b) i

private theorem sameCycle_evenEnd (a b : Matching m)
    {u v : Matching.Evens m ⊕ Matching.Evens m} (h : (seamWeb a b).next.SameCycle u v) :
    (a.evenPerm b).SameCycle (evenEnd u) (evenEnd v) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa only [pow_zero, Perm.one_apply] using Perm.SameCycle.rfl
  | succ n ih =>
    simpa only [pow_succ', Perm.mul_apply] using ih.trans (sameCycle_next_evenEnd a b _)

private theorem sameCycle_upper (a b : Matching m) {i j : Matching.Evens m}
    (h : (a.evenPerm b).SameCycle i j) : (seamWeb a b).next.SameCycle (.inl i) (.inl j) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa only [pow_zero, Perm.one_apply] using Perm.SameCycle.rfl
  | succ n ih =>
    simpa only [pow_succ', Perm.mul_apply] using
      ih.trans (show (seamWeb a b).next.SameCycle (.inl ((a.evenPerm b ^ n) i))
        (.inl (a.evenPerm b ((a.evenPerm b ^ n) i))) from ⟨2, rfl⟩)

private def seamCyclesEquiv (a b : Matching m) :
    Quotient (Perm.SameCycle.setoid (seamWeb a b).next) ≃
      Quotient (Perm.SameCycle.setoid (a.evenPerm b)) where
  toFun := Quotient.map evenEnd (fun _ _ h => sameCycle_evenEnd a b h)
  invFun := Quotient.map Sum.inl (fun _ _ h => sameCycle_upper a b h)
  left_inv x := Quotient.inductionOn x (fun
    | .inl _ => rfl
    | .inr i => Quotient.sound
      ((Perm.SameCycle.refl (seamWeb a b).next (.inr i)).apply_right.symm))
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

/-- The cycles of the subdivided web correspond to the connected components
of the actual planar round. Each half-arc marks its component by its even
endpoint (F l.1203–1206, 1296–1300). -/
def seamComponentsEquiv (a b : Matching m) :
    Quotient (Perm.SameCycle.setoid (seamWeb a b).next) ≃
      _root_.ConnectedComponents (carrier a b) :=
  (seamCyclesEquiv a b).trans (componentsEquiv a b)

variable {R k : Type} [CommRing R] (P : Pigments R)

/-- The closed flat foam object with one label for every upper and lower arc
(F l.1203–1206). -/
def seamObj (a b : Matching m) : FoamCat P k Empty :=
  ⟨Matching.Evens m ⊕ Matching.Evens m, seamWeb a b, 0⟩

private def openObj (a b : Matching m) : FoamCat P k (Matching.Evens m) :=
  ⟨Matching.Evens m, ⟨a.evenPerm b, Function.Embedding.refl _⟩, 0⟩

private abbrev glue {C : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] :=
  FoamCat.reindex (P := P) (k := k) (Function.Embedding.ofIsEmpty : Empty ↪ C)

private def allCuts : Finset (Matching.Evens m) := Finset.univ

private def seamLabels (a b : Matching m) :
    (allCuts (m := m) : Type) ⊕ Matching.Evens m ≃ Matching.Evens m ⊕ Matching.Evens m :=
  (sumComm _ _).trans (sumCongr (Equiv.refl _)
    ((subtypeUnivEquiv Finset.mem_univ).trans (a.evenPerm b)))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem glue_openObj (a b : Matching m) :
    (glue P (k := k)).obj (openObj P a b) =
      MatchingModel.roundedObj P (Gl2DiskTheory.arcGenerator P a)
        (Gl2DiskTheory.arcGenerator P b) 0 :=
  congrArg (fun W : Web Empty (Matching.Evens m) => (⟨_, W, 0⟩ : FoamCat P k Empty))
    (Web.ext (Equiv.ext fun i => Subtype.ext (roundedDiagram_next (k := k) P a b i).symm)
      (Function.Embedding.ext fun i => nomatch i))

private theorem glue_cutObj (a b : Matching m) :
    ((glue P (k := k)).obj ((openObj P a b).cutStrands allCuts (fun _ => false))).relabel
        (seamLabels a b) = seamObj P a b := by
  refine congrArg (fun W : Web Empty (Matching.Evens m ⊕ Matching.Evens m) =>
    (⟨_, W, 0⟩ : FoamCat P k Empty))
    (Web.ext (Equiv.ext ?_) (Function.Embedding.ext fun i => nomatch i))
  rintro (i | j)
  · exact congrArg (seamLabels a b)
      ((openObj P (k := k) a b).web.cutStrands_next_out allCuts (fun _ => false)
        ⟨i, Finset.mem_univ i⟩)
  · exact congrArg Sum.inl ((a.evenPerm b).apply_symm_apply j)

/-- The rounded matching complex and its diagram with every seam point marked
are compared by the subdivision cylinders and their inverses
(F l.1203–1206, 1296–1300). -/
def seamComplexIso (a b : Matching m) :
    (Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).complex ≅
      (Diagram.flat (seamObj P a b)).complex :=
  let X := openObj P (k := k) a b
  let Y := X.cutStrands allCuts (fun _ => false)
  let h := X.exists_cutStrands allCuts (fun _ => false)
  let e := (glue P (k := k)).mapIso h.choose.iso
  Cx.singleIso ((eqToIso (glue_openObj P (k := k) a b)).symm ≪≫ e ≪≫
    ((glue P (k := k)).obj Y).relabelIso (seamLabels a b) ≪≫
    eqToIso (glue_cutObj P a b)) 0

end ExoticS4.Movie.RoundedMatching
