module

public import ExoticS4.Paper.PageEstimate.TranslatedBar
public import ExoticS4.Lib.Homological.DGCat.ColorHomRoof

/-! # The unprojected first arrow and the marked translation of (13.1) -/

@[expose] public section

namespace ExoticS4.PageEstimate

open DGCat GComplex Strict

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- Under the marked trace reading, the corrected placement intertwines
both faces on arbitrary Homs at the actual localized fork (X l.5467–5469,
7997–8001). The derivations refer to chosen strict Hom coordinates. -/
theorem localizedFork_translated_faces (j : Fin 2)
    (δ : HomDerivation (S.slotAlg (incidentSlots j))) (ε : HomDerivation P.R3f)
    (t₀ : let e := incidentSlots j; let b := M.slotVacuum e; ((S.slotAlg e).Hom b b).V)
    (htrace : let e := incidentSlots j; let b := M.slotVacuum e
      (δ.deriv b b).f t₀ = (M.slotFirstJet e).cycle b)
    (d : P.R3f.Obj) :
    let e := incidentSlots j
    let b := M.slotVacuum e
    let F := P.localizedForkCollar j
    let a := F.obj b
    let u := ((δ.placement ε F).map b b).f (t₀, (M.slotFirstJet e).cycle b)
    let v := (F.dualNumbers.map b b).f (t₀, 0)
    ∀ (x : (P.R3f.Hom d a).dualNumbers.V) (y : (P.R3f.Hom a d).dualNumbers.V),
      P.R3f.dualNumbers.compL d a a u ((ε.shiftHom 1 _ _).f x) =
        (ε.shiftHom 1 _ _).f (P.R3f.dualNumbers.compL d a a v x) ∧
      P.R3f.dualNumbers.compL a a d ((ε.shiftHom 1 _ _).f y) u =
        (ε.shiftHom 1 _ _).f (P.R3f.dualNumbers.compL a a d y v) :=
  let e := incidentSlots j
  let b := M.slotVacuum e
  have mark : (δ.shiftHom 1 b b).f (t₀, 0) = (t₀, (M.slotFirstJet e).cycle b) :=
    Prod.ext rfl (show 0 + (1 : k) • (δ.deriv b b).f t₀ = _ from by rw [one_smul, zero_add, htrace])
  fun x y => mark ▸ δ.collar_faces ε (P.localizedForkCollar j) b b d (t₀, 0) x y

/-- An ordinary unprojected presentation over the named sectorwise (13.1),
additional to `PageEstimate` (X l.7979–8001, 8081–8089). The projection
comparisons are graph comparisons under the units. -/
structure UnprojectedDiagram where
  /-- The localized bar over the three jet collars at seam 3 (X l.7982–7984). -/
  first : DGCat k
  /-- The localized bar with the full pants at seam 3, over the classical collars. -/
  second : DGCat k
  /-- Insert the classical pants unit at outer length zero. -/
  enter : DGFunctor P.Fp first
  /-- Change the jet collars to classical collars and the classical pants to the full pants. -/
  upper : DGFunctor first second
  /-- Enlarge the three neighboring pants and sew over their full cuffs. -/
  finish : DGFunctor second M.Rf
  /-- The common graph and marked relative diagonal for the two paths of X l.7997–8001. -/
  balancing : DGFunctor.CommonSewing ((enter.comp upper).comp finish) (P.lower.comp P.omit3f)
  /-- Projection of the first upper vertex to the named sector. -/
  proj₁ : ∀ χ, DGFunctor first (P.F1 χ)
  /-- Projection of the second upper vertex to the named sector. -/
  proj₂ : ∀ χ, DGFunctor second (P.F2 χ)
  split₁ : ∀ a b, JointlyQuasiIso ((proj₁ true).map a b) ((proj₁ false).map a b)
  split₂ : ∀ a b, JointlyQuasiIso ((proj₂ true).map a b) ((proj₂ false).map a b)
  /-- Identify the projected unit insertion with the specified sector equivalence. -/
  enterSector : ∀ χ, DGFunctor.CommonSewing (enter.comp (proj₁ χ)) (P.toF1 χ)
  /-- Compare the projected change of pants with the specified first sector arrow. -/
  upperSector : ∀ χ, DGFunctor.CommonSewing (upper.comp (proj₂ χ)) ((proj₁ χ).comp (P.f12 χ))
  /-- Identify the last change of cuffs with the specified map to the final sector. -/
  finishSector : ∀ χ,
    DGFunctor.CommonSewing (finish.comp (M.sectors.proj χ)) ((proj₂ χ).comp (P.f2R χ))

variable {P} (A : UnprojectedDiagram P) {U V : DGCat k}
    (I : ColorHomMarking A.first U) (J : ColorHomMarking A.second V)

/-- Apply the marked reduction to the first unprojected page arrow, including
non-endomorphism corners (X l.7739–7745, 7997–8001). -/
theorem upper_marked_reduction (a b : A.first.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    J.reduction _ _ (I.arrow J A.upper a b x) = (A.upper.map a b).mapH (I.reduction a b x) :=
  I.reduction_arrow J A.upper a b x

/-- Both graph actions on the constructed lifts of a named pair of ordinary
sheets (X l.8050–8053, 8081–8087). The remaining geometric input identifies
the pure-color legs and the ordinary normalized volume. -/
theorem upper_marked_sheet (p : ∀ a, (A.first.Hom a a).H) (q : ∀ b, (A.second.Hom b b).H)
    (central : ∀ b d (x : (A.second.Hom b d).H),
      (A.second.comp b d d).mapH₂ (q d) x = (A.second.comp b b d).mapH₂ x (q b))
    (placed : ∀ a, (A.upper.map a a).mapH (p a) = q (A.upper.obj a))
    (a : A.first.Obj) (d : A.second.Obj)
    (x : (V.Hom (J.incl.obj (A.upper.obj a)) (J.incl.obj d)).H) :
    (V.comp _ _ _).mapH₂ (J.liftClass d (q d)) x =
      (V.comp _ _ _).mapH₂ x (I.arrow J A.upper a a (I.liftClass a (p a))) :=
  I.graph_sheet J A.upper p q central placed a d x

/-- The comparison with the *specified* sector arrow, on every translated
input Hom. Both routes land in the dual-number extension of the very same
marked common diagonal of `upperSector` (X l.7997–8001, 8081–8087). -/
theorem upper_sector_marked (χ : Bool) {W : DGCat k} (L : ColorHomMarking (P.F2 χ) W)
    (a b : A.first.Obj) (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    let F := A.upper.comp (A.proj₂ χ)
    let G := (A.proj₁ χ).comp (P.f12 χ)
    let Q := A.upperSector χ
    (Q.first.app a b).dualNumbers.mapH
        ((L.coord (F.obj a) (F.obj b)).symm (I.arrow L F a b x)) =
      (Q.second.app a b).dualNumbers.mapH
        ((L.coord (G.obj a) (G.obj b)).symm (I.arrow L G a b x)) :=
  I.commonDiagonal L _ _ (A.upperSector χ).toCommonDiagonal a b x

/-- The two full unprojected paths of the chosen presentation still
agree on the marked Hom in the extended balancing model, before sign
projection (X l.7997–8001). -/
theorem unprojected_marked_balancing {T W : DGCat k} (K₀ : ColorHomMarking P.Fp T)
    (L : ColorHomMarking M.Rf W) (a b : P.Fp.Obj)
    (x : (T.Hom (K₀.incl.obj a) (K₀.incl.obj b)).H) :
    let upper := (A.enter.comp A.upper).comp A.finish
    let lower := P.lower.comp P.omit3f
    (A.balancing.first.app a b).dualNumbers.mapH
        ((L.coord _ _).symm (K₀.arrow L upper a b x)) =
      (A.balancing.second.app a b).dualNumbers.mapH
        ((L.coord _ _).symm (K₀.arrow L lower a b x)) :=
  K₀.commonDiagonal L _ _ A.balancing.toCommonDiagonal a b x

end ExoticS4.PageEstimate
