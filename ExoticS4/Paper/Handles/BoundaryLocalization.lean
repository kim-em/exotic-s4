/-
The homogeneous first-jet square in Theorem 8.5(3), X l.5476–5487.
-/
module

public import ExoticS4.Paper.Handles.Relative

/-! # First-jet fractions for the marked cuff map -/

@[expose] public section

namespace ExoticS4.Handles

variable {k : Type} [Field k] {C D : DGCat k}

/-- A strict central model for the degree `(-2,2)` coefficient of a paired sweep
(F l.2458–2461, X l.5458–5469). Its geometric identification is a separate input. -/
structure FirstJet (C : DGCat k) where
  /-- A closed representative of the first squared-trace jet at each object. -/
  cycle : ∀ a, (C.Hom a a).V
  closed : ∀ a, (C.Hom a a).d (cycle a) = 0
  degree : ∀ a, cycle a ∈ (C.Hom a a).deg (-2) 2
  central : ∀ a b (x : (C.Hom a b).V),
    C.compL a b b (cycle b) x = C.compL a a b x (cycle a)

/-- Postcomposition by the first jet, equal to precomposition by centrality. -/
def FirstJet.mul (j : FirstJet C) (a b : C.Obj) : Module.End k (C.Hom a b).V :=
  C.compL a b b (j.cycle b)

/-- The first-jet telescope changes the two gradings in opposite directions,
so it leaves the total degree unchanged (X l.8003–8014). -/
theorem FirstJet.mul_mem (j : FirstJet C) {a b : C.Obj} {h q : ℤ}
    {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    j.mul a b x ∈ (C.Hom a b).deg (h - 2) (q + 2) :=
  C.compL_mem a b b (j.degree b) hx (by omega) (by omega)

/-- The homogeneous transition commutes with the differential, since its
homological degree is even (X l.8003–8014). -/
theorem FirstJet.mul_d (j : FirstJet C) (a b : C.Obj) (x : (C.Hom a b).V) :
    (C.Hom a b).d (j.mul a b x) = j.mul a b ((C.Hom a b).d x) := by
  simp [FirstJet.mul, C.d_compL, j.closed, (C.Hom b b).sgn_deg (-2) 2 _ (j.degree b)]

/-- Both placements read the same jet in the common target (X l.5458–5469). -/
def FirstJet.PreservedBy (j : FirstJet C) (j' : FirstJet D) (f : C.DGFunctor D) : Prop :=
  ∀ a, (f.map a a).f (j.cycle a) = j'.cycle (f.obj a)

/-- The marked first jet is preserved through successive placements. -/
theorem FirstJet.PreservedBy.comp {E : DGCat k} {j : FirstJet C} {j' : FirstJet D}
    {j'' : FirstJet E} {f : C.DGFunctor D} {g : D.DGFunctor E}
    (hf : j.PreservedBy j' f) (hg : j'.PreservedBy j'' g) :
    j.PreservedBy j'' (f.comp g) :=
  fun a => (congrArg (g.map (f.obj a) (f.obj a)).f (hf a)).trans (hg (f.obj a))

/-- The transition obtained by multiplying by a finite list of denominators.
Lists allow all mixed monomials in the chosen first jets (X l.5483–5487). -/
def jetProduct {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) :
    List ι → Module.End k (C.Hom a b).V
  | [] => 1
  | i :: is => (jets i).mul a b * jetProduct jets a b is

/-- The cycle-and-boundary presentation of the homogeneous telescope on Hom complexes.
At a denominator word of length `r` the bidegree is shifted by `(2r,-2r)`.
Surjectivity after clearing denominators and the torsion relation characterize
cohomology of the telescope. The chain-level geometric model and rectified central
actions are construction inputs (F l.3155–3179, X l.5483–5487, 8003–8014). -/
structure FirstJetLocalization {ι : Type} (jets : ι → FirstJet C)
    (localizedJets : ι → FirstJet D) (loc : C.DGFunctor D) : Prop where
  objects : Function.Surjective loc.obj
  preserves : ∀ i, (jets i).PreservedBy (localizedJets i) loc
  invertible : ∀ i a b, let H := D.Hom a b
    let m := (localizedJets i).mul a b
    (∀ y, H.d y = 0 → ∃ x z, H.d x = 0 ∧ m x = y + H.d z) ∧
    (∀ x z, H.d x = 0 → m x = H.d z → ∃ w, x = H.d w)
  fractions : ∀ a b (y : (D.Hom (loc.obj a) (loc.obj b)).V),
    (D.Hom (loc.obj a) (loc.obj b)).d y = 0 →
    ∃ s : List ι, ∃ x z, (C.Hom a b).d x = 0 ∧
      jetProduct localizedJets (loc.obj a) (loc.obj b) s y =
        (loc.map a b).f x + (D.Hom (loc.obj a) (loc.obj b)).d z
  torsion : ∀ a b x z, (C.Hom a b).d x = 0 →
    (loc.map a b).f x = (D.Hom (loc.obj a) (loc.obj b)).d z →
    ∃ s : List ι, ∃ w, jetProduct jets a b s x = (C.Hom a b).d w

/-- Localization of the specified arrow at the specified source and target jets,
on a single commuting square (X l.5483–5487). -/
structure FirstJetSquare {ι : Type} {C' D' : DGCat k}
    (f : C.DGFunctor D) (g : C'.DGFunctor D')
    (src : ι → FirstJet C) (tgt : ι → FirstJet D) where
  /-- Localization of the source of the ordinary cuff comparison. -/
  source : C.DGFunctor C'
  /-- Localization of the target of the ordinary cuff comparison. -/
  target : D.DGFunctor D'
  /-- The images of the selected jets on the localized source. -/
  sourceJets : ι → FirstJet C'
  /-- The images of the selected jets on the localized target. -/
  targetJets : ι → FirstJet D'
  preserves : ∀ i, (src i).PreservedBy (tgt i) f
  preservesLocalized : ∀ i, (sourceJets i).PreservedBy (targetJets i) g
  sourceLocalization : FirstJetLocalization src sourceJets source
  targetLocalization : FirstJetLocalization tgt targetJets target
  square : source.comp g = f.comp target

end ExoticS4.Handles
