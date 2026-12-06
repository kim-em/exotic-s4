module

public import ExoticS4.Lib.Annular.ReducedBand
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BoundaryDots

/-!
# Port potential under cutting and sewing

F l.1599–1613 and 1628–1637 express the disk potential as a signed sum of port dots.
We compare these terms on the actual foam maps for sewing and reduction, as needed
for the mixed-colour cut of X l.4406–4418.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle FoamCat
open scoped Web

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R} {C C' : Type}

private def arcDot (X : FoamCat P k C) (a : X.E) : X ⟶ shiftObj X 2 :=
  homMk (X.web.dotMat P a) ((IsFoam.dot X.web a).of_eq (by simp [shiftObj]))

private abbrev sew (θ : Equiv.Perm C) (keep : C' ↪ C) : FoamCat P k C ⥤ FoamCat P k C' :=
  FoamCat.reglue θ ⋙ FoamCat.reindex keep

private theorem sew_map_arcDot (θ : Equiv.Perm C) (keep : C' ↪ C)
    (X : FoamCat P k C) (a : X.E) :
    (sew θ keep).map (arcDot X a) = arcDot ((sew θ keep).obj X) a := by
  apply FoamCat.hom_ext
  change ((X.web.reglue θ).reindex keep).proj ⬝ X.web.dotMat P a =
    ((X.web.reglue θ).reindex keep).dotMat P a
  simpa only [Web.reglue_dotMat] using Web.reindex_dotMat (P := P) (X.web.reglue θ) keep a

private theorem sewnDots_eq (θ : Equiv.Perm C) (keep : C' ↪ C)
    (X : FoamCat P k C) (c : C) (hc : c ∉ Set.range keep) :
    arcDot ((sew θ keep).obj X) (X.web.out c) =
      arcDot ((sew θ keep).obj X) (X.web.next (X.web.out (θ c))) := by
  apply FoamCat.hom_ext
  change ((X.web.reglue θ).reindex keep).dotMat P (X.web.out c) =
    ((X.web.reglue θ).reindex keep).dotMat P (X.web.next (X.web.out (θ c)))
  refine congrArg Matrix.diagonal (funext fun σ => ?_)
  by_cases hσ : ((X.web.reglue θ).reindex keep).Adm σ
  · simp only [Gl2.Pigments.dot, show σ (X.web.next (X.web.out (θ c))) = σ (X.web.out c) from
      (Web.reglue_bdIn X.web θ σ c).symm.trans (((Web.reindex_adm keep).mp hσ).2 c hc)]
  · simp only [Web.chi_neg hσ, zero_mul]

/-- The signed sum of the outgoing and incoming port dots (F (3.1), l.1599–1606).
The coefficients represent the weights on the two ends at each cut. The degree
two of the foam part is stored in its target shift. -/
def portPotential [Fintype C] (X : FoamCat P k C) (outWeight inWeight : C → k) :
    X ⟶ shiftObj X 2 :=
  ∑ c, (outWeight c • boundaryDot (.inl c) X - inWeight c • boundaryDot (.inr c) X)

/-- The potential is natural on fixed-end foam Homs (F l.1628–1632). -/
theorem portPotential_natural [Fintype C] (outWeight inWeight : C → k)
    {X Y : FoamCat P k C} (f : X ⟶ Y) :
    f ≫ portPotential Y outWeight inWeight =
      portPotential X outWeight inWeight ≫ shiftMap 2 f := by
  simp only [portPotential, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, boundaryDot_naturality]

private instance sewLinear (θ : Equiv.Perm C) (keep : C' ↪ C) :
    (sew (P := P) (k := k) θ keep).Linear k where
  map_smul {X Y} f r := by
    apply FoamCat.hom_ext
    exact Matrix.mul_smul ((X.web.reglue θ).reindex keep).proj r f.val

private theorem portPotential_pair [Fintype C] (X : FoamCat P k C)
    (outWeight inWeight : C → k) (θ : Equiv.Perm C) :
    portPotential X outWeight inWeight = ∑ c,
      (outWeight c • arcDot X (X.web.out c) -
        inWeight (θ c) • arcDot X (X.web.next (X.web.out (θ c)))) := by
  simp only [portPotential, Finset.sum_sub_distrib]
  exact congrArg ((∑ c, outWeight c • boundaryDot (.inl c) X) - ·)
    (Equiv.sum_comp θ (fun c => inWeight c • boundaryDot (.inr c) X)).symm

/-- Sewing a cut cancels its two terms when the joined ends have equal weight.
The remaining incoming weights use the new pairing of ends (F l.1628–1637). -/
theorem sew_portPotential [Fintype C] [Fintype C'] (θ : Equiv.Perm C) (keep : C' ↪ C)
    (X : FoamCat P k C) (outWeight inWeight : C → k)
    (hweight : ∀ c, c ∉ Set.range keep → outWeight c = inWeight (θ c)) :
    (FoamCat.reglue θ ⋙ FoamCat.reindex keep).map (portPotential X outWeight inWeight) =
      portPotential ((FoamCat.reglue θ ⋙ FoamCat.reindex keep).obj X)
        (outWeight ∘ keep) (inWeight ∘ θ ∘ keep) := by
  rw [portPotential_pair X outWeight inWeight θ]
  simp only [Functor.map_sum, Functor.map_sub, Functor.map_smul, sew_map_arcDot]
  trans ∑ c ∈ (Finset.univ : Finset C').map keep,
    (outWeight c • arcDot ((sew θ keep).obj X) (X.web.out c) -
      inWeight (θ c) • arcDot ((sew θ keep).obj X) (X.web.next (X.web.out (θ c))))
  · refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
    have hcut : c ∉ Set.range keep := fun ⟨d, hd⟩ =>
      hc (Finset.mem_map.mpr ⟨d, Finset.mem_univ d, hd⟩)
    rw [hweight c hcut, sewnDots_eq θ keep X c hcut, sub_self]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact congrArg
      (fun p => outWeight (keep d) • arcDot ((sew θ keep).obj X) (X.web.out (keep d)) -
        inWeight (θ (keep d)) • arcDot ((sew θ keep).obj X) p)
      (Web.reglue_next_out X.web θ (keep d)).symm

/-- The two seam pairings in an actual planar stack cancel their matching port terms
in the reduced foam category (F l.1196–1200, 1628–1637 and X l.4406–4418). -/
theorem reduced_glue_portPotential {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D))
    (outLeft inLeft : A ⊕ B → k) (outRight inRight : B ⊕ D → k)
    (hLeft : ∀ b, outLeft (.inr b) = inRight (.inl b))
    (hRight : ∀ b, outRight (.inl b) = inLeft (.inr b)) :
    (FoamCat₀.reduce P k _).map (glue.map
        (portPotential (tensorObj X Y) (Sum.elim outLeft outRight) (Sum.elim inLeft inRight))) =
      (FoamCat₀.reduce P k _).map
        (portPotential (obj X Y) (Sum.elim (outLeft ∘ Sum.inl) (outRight ∘ Sum.inr))
          (Sum.elim (inLeft ∘ Sum.inl) (inRight ∘ Sum.inr))) := by
  apply congrArg (FoamCat₀.reduce P k (A ⊕ D)).map
  refine (sew_portPotential seam exterior (tensorObj X Y)
    (Sum.elim outLeft outRight) (Sum.elim inLeft inRight) ?_).trans ?_
  · exact fun c hc => match c with
      | .inl (.inl a) => (hc ⟨.inl a, rfl⟩).elim
      | .inl (.inr b) => hLeft b
      | .inr (.inl b) => hRight b
      | .inr (.inr d) => (hc ⟨.inr d, rfl⟩).elim
  · exact congrArg₂ (portPotential (obj X Y))
      (funext fun c => match c with | .inl _ => rfl | .inr _ => rfl)
      (funext fun c => match c with | .inl _ => rfl | .inr _ => rfl)

end ExoticS4.Annular.PlanarStack
