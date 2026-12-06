module

public import ExoticS4.Lib.Annular.ArcChains
public import ExoticS4.Lib.Strict.Adjunction

/-!
# Representability of the cup on matching generators

F l.1191–1212 takes the perfect closure before asking for the reflected adjoints
of l.1248–1255 and 1519–1528. Closing the U08 two-foot cup gives a circle with
two shifted summands. The matching subcategories used for C1 detect its Hom
kernel, but have no zero-foot object representing it.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Annular

open CategoryTheory

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

open Classical in
/-- Forgetting quantum degrees, the total dimension on matching generators is
two to the number of closed circles (F l.1203–1212). -/
theorem matchingDisk_hom_finrank {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a b).V = 2 ^ a.circleCount b :=
  (Module.finrank_eq_card_basis
    (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r b))).trans
      (Fintype.card_finset.trans (congrArg (2 ^ ·) (Matching.circles_toArc a b P k r)))

/-- The zero differentials on the matching generators give the same total
dimension on cohomology (F l.1192–1194, 1203–1212). -/
theorem matchingDisk_homology_finrank {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a b).H = 2 ^ a.circleCount b :=
  let A := (matchingDisk hT r).Hom a b
  (LinearEquiv.ofBijective (A.clsMap rfl) (A.clsMap_bijective rfl)).finrank_eq.symm.trans
    (matchingDisk_hom_finrank hT r a b)

/-- The cup identity and its dot occur separately in quantum degrees zero and
two. Their distinction survives on cohomology (F l.1206–1211). -/
theorem matchingCup_graded_ranks (s a : Matching 1) :
    let E := (matchingDisk hT s).Hom a a
    Module.finrank k (E.Hdeg 0 0) = 1 ∧ Module.finrank k (E.Hdeg 0 2) = 1 :=
  let rank (q : ℤ) := (Arc₀.homDegEquivHdeg hT
    (Matching.toArc P k s a) (Matching.toArc P k s a) q).finrank_eq.symm.trans
      ((Matching.finrank_homDeg_toArc a a P k hT s q).trans
        (congrArg (fun c => arcRank 1 c q) a.circleCount_self))
  ⟨(rank 0).trans (by decide : arcRank 1 1 0 = 1),
    (rank 2).trans (by decide : arcRank 1 1 2 = 1)⟩

private theorem circleCount_zero (a b : Matching 0) : a.circleCount b = 0 :=
  by simp [Matching.circleCount]

/-- The bent two-foot cup cannot be represented by any singly shifted
zero-foot matching. This excludes even a zigzag on their Hom complexes,
before any naturality or higher coherence is imposed (F l.1203–1212,
1248–1255 and 1519–1528). -/
theorem matchingCup_not_representable (r : Matching 0) (s a : Matching 1)
    (x y : Matching 0) (q : ℤ) :
    ¬ GComplex.QuasiIsomorphic ((matchingDisk hT s).Hom a a)
      (((matchingDisk hT r).Hom x y).qshift q) := by
  rintro ⟨Z, f, g, hf, hg⟩
  have e := (LinearEquiv.ofBijective f.mapH hf).symm.trans
    (LinearEquiv.ofBijective g.mapH hg)
  have ranks : Module.finrank k ((matchingDisk hT s).Hom a a).H =
      Module.finrank k ((matchingDisk hT r).Hom x y).H := e.finrank_eq
  simp only [matchingDisk_homology_finrank, Matching.circleCount_self,
    circleCount_zero, pow_one, pow_zero] at ranks
  exact (by decide : (2 : ℕ) ≠ 1) ranks

private theorem no_matching_hom_equiv (r : Matching 0) (s a : Matching 1) (x y : Matching 0)
    (e : ((matchingDisk hT s).Hom a a).V ≃ₗ[k] ((matchingDisk hT r).Hom x y).V) : False :=
  (by decide : (2 : ℕ) ≠ 1) (by simpa only [matchingDisk_hom_finrank,
    Matching.circleCount_self, circleCount_zero, pow_one, pow_zero] using e.finrank_eq)

variable {r : Matching 0} {s : Matching 1}
  (F : DGCat.DGFunctor (matchingDisk hT r) (matchingDisk hT s))
  (G : DGCat.DGFunctor (matchingDisk hT s) (matchingDisk hT r))

/-- In the matching-only C1 model, no object-valued normalized right adjoint
can implement the U08 cup. Test the mate at the empty input and its placed
cup (F l.1519–1524). -/
theorem no_matching_right_adjunction : IsEmpty (Strict.NormalizedAdjunction F G) :=
  ⟨fun adj => no_matching_hom_equiv hT r s (F.obj r) r (G.obj (F.obj r))
    (LinearEquiv.ofBijective (adj.mate r (F.obj r)).f
      ⟨Function.LeftInverse.injective (adj.unmate_mate r (F.obj r)),
        Function.RightInverse.surjective (adj.mate_unmate r (F.obj r))⟩)⟩

/-- The other bend has the same obstruction at the other end of its Hom
kernel (F l.1525–1528). -/
theorem no_matching_left_adjunction : IsEmpty (Strict.NormalizedAdjunction G F) :=
  ⟨fun adj => no_matching_hom_equiv hT r s (F.obj r) (G.obj (F.obj r)) r
    (LinearEquiv.ofBijective (adj.unmate (F.obj r) r).f
      ⟨Function.LeftInverse.injective (adj.mate_unmate (F.obj r) r),
        Function.RightInverse.surjective (adj.unmate_mate (F.obj r) r)⟩)⟩

end ExoticS4.Gl2.Annular
