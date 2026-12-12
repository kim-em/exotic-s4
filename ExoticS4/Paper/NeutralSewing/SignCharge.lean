module

public import ExoticS4.Paper.NeutralSewing.Projection
public import Mathlib.GroupTheory.Torsion

/-!
# Sign generators on the torsion subgroup

For the sign action of X l.2791-2792, each charge automorphism preserves torsion.
The relations on the sewing charges are hypotheses. These restrictions and the
negation formula in `GammaTorsion` describe the sign action at the level of the
formal models. The identification of `SewingCharge` with `Gamma` (X l.2790) is
not yet formalized; see PI-058 in `blueprint/paper-issues.md`.
-/

@[expose] public section

namespace ExoticS4.NeutralSewing.RootedModel

variable {k : Type} [CommRing k] (M : RootedModel k)

/-- Each sign generator (X l.2791-2792) maps the torsion subgroup onto itself. -/
theorem sign_map_torsion (s : M.PageCut ⊕ Fin 4) :
    (M.signCharge s).toAddMonoidHom '' (AddCommGroup.torsion M.Charge : Set M.Charge) =
      AddCommGroup.torsion M.Charge :=
  congrArg SetLike.coe (M.signCharge s).map_torsion

variable (h_invol : ∀ s (x : M.Charge), M.signCharge s (M.signCharge s x) = x)

/-- The restriction of a sign generator (X l.2791-2792) to torsion, with itself as inverse. -/
noncomputable def signTorsionEquiv (s : M.PageCut ⊕ Fin 4) :
    AddCommGroup.torsion M.Charge ≃+ AddCommGroup.torsion M.Charge :=
  let f (x : AddCommGroup.torsion M.Charge) : AddCommGroup.torsion M.Charge :=
    ⟨M.signCharge s x, AddCommGroup.le_comap_torsion (M.signCharge s).toAddMonoidHom x.property⟩
  { toFun := f
    invFun := f
    left_inv := fun x => Subtype.ext (h_invol s x)
    right_inv := fun x => Subtype.ext (h_invol s x)
    map_add' := fun x y => Subtype.ext (map_add (M.signCharge s) x.val y.val) }

/-- The square of each restricted sign generator is the identity (X l.2791-2792). -/
theorem signTorsionEquiv_involutive (s : M.PageCut ⊕ Fin 4)
    (x : AddCommGroup.torsion M.Charge) :
    signTorsionEquiv M h_invol s (signTorsionEquiv M h_invol s x) = x :=
  Subtype.ext (h_invol s x)

/-- Commuting sign generators on charges commute on torsion (X l.2791-2792). -/
theorem signTorsionEquiv_commute
    (h_comm : ∀ s t (x : M.Charge),
      M.signCharge s (M.signCharge t x) = M.signCharge t (M.signCharge s x))
    (s t : M.PageCut ⊕ Fin 4) (x : AddCommGroup.torsion M.Charge) :
    signTorsionEquiv M h_invol s (signTorsionEquiv M h_invol t x) =
      signTorsionEquiv M h_invol t (signTorsionEquiv M h_invol s x) :=
  Subtype.ext (h_comm s t x)

end ExoticS4.NeutralSewing.RootedModel
