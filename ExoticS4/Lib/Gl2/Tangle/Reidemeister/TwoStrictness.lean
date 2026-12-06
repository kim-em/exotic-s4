module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two
public import ExoticS4.Lib.Gl2.Tangle.HomRetraction

/-!
# Strictness of the antiparallel bigon comparison

The change of diagram in F l.1257–1263 and 1272–1283 uses Reidemeister
homotopy equivalences. Already an antiparallel bigon has a nonzero summand
in degree −1, so its unreduced complex cannot be strictly identified with
the single planar web by a degree-zero chain isomorphism.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

private theorem noIso_of_missing_degree {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} (i : K.X.ι) (hi : 𝟙 (K.X.X i) ≠ 0)
    (h : ∀ j, L.deg j ≠ K.deg i) : ¬ Nonempty (K ≅ L) := by
  rintro ⟨e⟩
  have hzero (j : L.X.ι) : e.hom.f i j = 0 := by
    by_contra hn
    exact h j ((e.hom.deg i j hn).trans (add_zero _))
  have he := congrArg (fun f : K ⟶ K => f.f i i) e.hom_inv_id
  apply hi
  simpa only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.id_apply_self, hzero,
    Limits.zero_comp, Finset.sum_const_zero] using he.symm

/-- No degree-zero chain isomorphism can implement the antiparallel RII move
on its original cube of resolutions (F l.1257–1263 and 1272–1283). -/
theorem antiparallel_not_chainIso [Nontrivial R] :
    ¬ Nonempty (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀ ≅
      Cx.single swapArcs 0) := by
  apply noIso_of_missing_degree (false, false)
  · let W := (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀).X.X (false, false)
    let σ : W.E → Bool := fun _ => false
    intro h
    have he : (W.web.proj : Matrix _ _ R) σ σ = 0 :=
      congrArg (fun f : W ⟶ W => f.val σ σ) h
    rw [Web.proj_apply_self, Web.chi_pos (show W.web.Adm σ from fun _ _ => rfl)] at he
    exact one_ne_zero he
  · exact fun _ => (by decide : (0 : ℤ) ≠ -1)

/-- On the whole bigraded endomorphism complex, the same RII move is a
deformation retraction with the computed Reidemeister homotopies
(F l.1257–1263 and 1272–1283). -/
def antiparallelHomRetract :
    let K := bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀
    let L := Cx.single (swapArcs (P := P) (k := k)) 0
    GComplex.DeformationRetract (homComplex K K) (homComplex L L) :=
  homDeformationRetract antiparallelEquiv antiparallelEquiv (fun _ => rfl) (fun _ => rfl)

end ExoticS4.Gl2.Tangle.FoamCat
