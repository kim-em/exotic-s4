module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CanonicalCups
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosedDiagrams
public import ExoticS4.Lib.Gl2.BrundanStroppel.DiagonalProduct

/-!
# Diagram coordinates on reduced matching Homs

The basis of the all-cup corner is the actual dotted basis of the reduced arc Hom,
indexed by middle weights through the circle orientations of X 3984–3996.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open CategoryTheory Equiv

variable {m : ℕ}

/-- The canonical cups of an all-cup weight recover its matching diagram. -/
def matchingDiagramEquiv (a b : Matching m) :
    HomDiagram (.ofMatching a) (.ofMatching b) ≃ ExtendedHomDiagram (cupWeight a) (cupWeight b) :=
  Equiv.cast (by rw [ExtendedHomDiagram, cups_cupWeight, cups_cupWeight])

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (r : Matching m) (a b : Matching m)

/-- The cycle-to-circle equivalence transported across `Matching.toArc_perm`. -/
def cornerCircleEquiv :
    Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)) ≃ Circle a b :=
  (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
    (Matching.toArc_perm a b P k r))).trans (Matching.cyclesEvenPermEquiv a b)

/-- The basis labels of the reduced matching Hom, interpreted in the extended diagram space
(Brundan–Stroppel I, (6.7)–(6.8), X 3984–3996). -/
def cornerDiagramEquiv :
    Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))) ≃
      ExtendedHomDiagram (cupWeight a) (cupWeight b) :=
  (cornerCircleEquiv (P := P) (k := k) r a b).finsetCongr.trans
    ((closedDiagramEquiv a b).trans (matchingDiagramEquiv a b))

/-- Reindex the genuine reduced matching Hom basis by the extended block's oriented diagrams.
No choice of a linear basis is made in the comparison (X 3984–3996). -/
def cornerBasis (hT : Transcendental k P.teeVal) :
    Module.Basis (ExtendedHomDiagram (cupWeight a) (cupWeight b)) k
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
        (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b)) :=
  (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r b)).reindex
    (cornerDiagramEquiv (P := P) (k := k) r a b)

/-- Reading a dotted basis vector in the matching corner gives the same reduced
morphism, now indexed by its oriented diagram. -/
@[simp] theorem cornerBasis_apply_diagramEquiv (hT : Transcendental k P.teeVal)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    cornerBasis r a b hT (cornerDiagramEquiv (P := P) (k := k) r a b S) =
      Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) S := by
  simp only [cornerBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Arc₀.dotted₀Basis, Module.Basis.mk_apply]

@[simp] theorem cornerBasis_repr_apply_diagramEquiv (hT : Transcendental k P.teeVal)
    (f : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b))
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    (cornerBasis r a b hT).repr f (cornerDiagramEquiv (P := P) (k := k) r a b S) =
      (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r b)).repr f S := by
  simp only [cornerBasis, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]

private theorem cast_homDiagram_weight {a b a' b' : CupDiagram m}
    (ha : a = a') (hb : b = b') (d : HomDiagram a b) :
    (Equiv.cast (congrArg₂ HomDiagram ha hb) d).val = d.val := by
  subst a'
  subst b'
  rfl

private theorem cast_homDiagram_degree {a b a' b' : CupDiagram m}
    (ha : a = a') (hb : b = b') (d : HomDiagram a b) :
    (Equiv.cast (congrArg₂ HomDiagram ha hb) d).degree = d.degree := by
  subst a'
  subst b'
  rfl

@[simp] theorem matchingDiagramEquiv_weight (a b : Matching m)
    (d : HomDiagram (.ofMatching a) (.ofMatching b)) :
    (matchingDiagramEquiv a b d).val = d.val := by
  unfold matchingDiagramEquiv
  exact cast_homDiagram_weight (cups_cupWeight a).symm (cups_cupWeight b).symm d

@[simp] theorem matchingDiagramEquiv_degree (a b : Matching m)
    (d : HomDiagram (.ofMatching a) (.ofMatching b)) :
    (matchingDiagramEquiv a b d).degree = d.degree := by
  unfold matchingDiagramEquiv
  exact cast_homDiagram_degree (cups_cupWeight a).symm (cups_cupWeight b).symm d

private theorem cast_quotient_mk {O : Type*} {ρ τ : Perm O} (h : ρ = τ) (x : O) :
    Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) h) (Quotient.mk _ x) =
      Quotient.mk _ x := by
  subst h
  rfl

@[simp] theorem cornerCircleEquiv_mk (x : Matching.Evens m) :
    cornerCircleEquiv (P := P) (k := k) r a b (Quotient.mk _ x) = circle a b x.val := by
  unfold cornerCircleEquiv
  simp only [Equiv.trans_apply, cast_quotient_mk (Matching.toArc_perm a b P k r) x]
  rw [circle_eq_pairOrbit]
  rfl

theorem cornerDiagramEquiv_apply
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    cornerDiagramEquiv (P := P) (k := k) r a b S =
      matchingDiagramEquiv a b
        (orientCircles a b (S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)) := by
  unfold cornerDiagramEquiv
  simp only [Equiv.trans_apply, Equiv.finsetCongr_apply, closedDiagramEquiv_apply]

theorem cornerDiagramEquiv_weight
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    (cornerDiagramEquiv (P := P) (k := k) r a b S).val =
      (orientCircles a b (S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)).val := by
  rw [cornerDiagramEquiv_apply, matchingDiagramEquiv_weight]

theorem cornerDiagramEquiv_degree_eq
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    (cornerDiagramEquiv (P := P) (k := k) r a b S).degree =
      (orientCircles a b
        (S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)).degree := by
  rw [cornerDiagramEquiv_apply, matchingDiagramEquiv_degree]

/-- The undotted matching generator has the weight that orients every circle
anticlockwise (X 3984–3996). -/
theorem cornerDiagramEquiv_empty_weight :
    ((cornerDiagramEquiv (P := P) (k := k) r a b) ∅).val =
      (orientCircles a b ∅).val := by
  simp only [cornerDiagramEquiv_weight, Finset.map_empty]

open Classical in
/-- The diagonal corner product agrees with surgery on the marked small circles.
A repeated clockwise circle vanishes, and otherwise the resulting diagram is
clockwise on the union (X 3992–3996). -/
theorem cornerBasis_end_comp (hT : Transcendental k P.teeVal)
    (S U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label U) =
      if Disjoint S U then cornerBasis r a a hT (label (S ∪ U)) else 0 := by
  dsimp only
  simpa only [cornerBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
    Arc₀.dotted₀_end_comp hT (Matching.toArc P k r a) S U

end ExoticS4.Gl2.BrundanStroppel
