module

public import ExoticS4.Lib.ArcGroup.ProjectiveQuotientJets
public import ExoticS4.Paper.Annular

/-!
# Faithful flatness of the moving-wire map on the projective quotient

The Iwahori and lifted flag-reflection data in `AnnularTheory` give finite
jet coverage once the image contains the constants. Applied to a compatible
coordinate morphism on the central quotient, this proves the faithful
flatness assertion of X §7, lines 4796–4808.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open scoped MatrixGroups PowerSeries

namespace ExoticS4.AnnularTheory

/-- The moving-wire morphism on the projective quotient is faithfully flat,
given its coordinate map, its compatibility with `T.nu`, and the lift of the
constant matrices. Finite-jet coverage is derived from the flag reflection. -/
theorem faithfullyFlat_of_flag_reflection {k : Type} [Field k] [IsAlgClosed k]
    (T : AnnularTheory k) (h2 : (2 : k) ≠ 0) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (points : T.Pi → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (points z) =
      ArcGroup.projectiveMatrixPoint k _ (ArcGroup.projectivizeConstDet (T.nu z)))
    (hc : ∀ b : GL (Fin 2) k, ∃ z, (T.nu z).val = GeneralLinearGroup.map PowerSeries.C b) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  ArcGroup.faithfullyFlat_of_constDet_trunc h2 f points T.nu hquot
    (ArcGroup.exists_trunc_eq_of_flag_reflection T.nu T.iwahori T.sigma T.weylConst
      T.iwahori_eq T.lemma_7_8 hc)

end ExoticS4.AnnularTheory
