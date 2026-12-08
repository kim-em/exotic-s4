/-
Paper X, Proposition 7.3 and Section 11.6: finite perverse truncations, from Proposition 7.2(2).
-/
module

public import ExoticS4.Paper.Heart.CompositionSeries
public import ExoticS4.Lib.Homological.DGCat.ConeExchange

/-!
# Sorting a finite filtration by shifted simples

Proposition X:7.3 (X 4202–4203) says that "the internal shifts of the products of irreducible
axis labels form the simples of a bounded finite-length heart for the grading `δ`", and
Section X:11.6 uses it in the clause "By finite perverse truncations and composition series"
(X 7574–7575). `Heart/CompositionSeries.lean` takes as a hypothesis a finite filtration by
shifted simples in *nondecreasing* perverse degree (`DGCat.SortedFiltration`): the existence of
the perverse truncations. This file proves that existence from Proposition X:7.2(2) alone.

`DGCat.SimpleFiltration L sorted l e M`: the left module `M` has a finite filtration whose
factors are the shifted simples `Hom(L μ, -)⟨a, b⟩`, `(μ, a, b)` running over the multiset `l`.
The first factor is a submodule: a step is a map `Hom(L μ, -)⟨a, b⟩ → M` whose cone is
filtered by the remaining factors. When `sorted` is true, the perverse degrees `a + b` of the
factors do not decrease along the filtration and are at least `e`.

* `SimpleFiltration.of_quasiIso`, `SimpleFiltration.of_quasiIso'`: filtrations are transported
  along objectwise quasi-isomorphisms, in both directions.
* `SimpleFiltration.insert`: **the exchange step.** If `S → M → Q` is a triangle with `S` a
  shifted simple and `Q` sorted, then `M` is sorted, with factors those of `Q` and `S`, or
  those of `Q` with one copy of `S[1]` removed. Let `S'` be the first factor of `Q`, of lower
  degree than `S`. The obstruction to lifting `S' → Q` to `M` is a class in
  `Hom(S', S[1])`, which is in perverse degree at most zero. By Proposition X:7.2(2) it
  vanishes, and `S'` is a submodule of `M` with quotient an extension of the rest of `Q` by
  `S` (induction), or it is a nonzero multiple of an identity, and then `M` is
  quasi-isomorphic to the rest of `Q`.
* `SimpleFiltration.sort`: **finite perverse truncations.** Every filtration by shifted
  simples can be sorted. The factors of the sorted filtration are those of the given one with
  some pairs `S`, `S[1]` removed.
* `SimpleFiltration.cone`: the cone of a map from a shifted simple `S` to a filtered module is
  filtered, with the extra factor `S[1]`.
* `SimpleFiltration.forall_deg_ge`: in a sorted filtration of a module whose values on the
  simples are in `δ ≥ n`, every factor has degree at least `n`.
* `SimpleFiltration.sort_of_cohGE`: **the factors of the cone of Lemma X:11.4** (X 6983–6984,
  "with `U` in perverse degrees at least `s` and all its simple factors of smaller width").
  Let `U` be filtered by `S[1]` and the factors `l` of a module `W`, where `S` occurs exactly
  once in `l` and `S[2]` does not occur. If the values of `U` on the simples are in `δ ≥ deg S`,
  then `U` has a sorted filtration whose factors are factors of `W` other than `S`.
* `SimpleFiltration.cone_ofElement`: the same for the fiber of a closed map `u : X → L ν` of
  bidegree `(0, 0)`, from a filtration of the module of `X` in which `L ν` occurs once and
  every other factor is a shift of a different simple.
* `SimpleFiltration.sortedFiltration`: a sorted filtration is a `DGCat.SortedFiltration`.

So the composition series of the cone of Lemma X:11.4 no longer uses the analysis of the
lowest quantum layer (X 6988–7067): once the nonzero map `S → W` is given, it follows from any
finite filtration of the stack `W`, such as the one by the states of the cube of resolutions
refined by filtrations of their powers by simples, in which `S` occurs once.
-/

@[expose] public noncomputable section

namespace ExoticS4

namespace GComplex

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- A composite of quasi-isomorphisms is a quasi-isomorphism. -/
theorem Hom.quasiIso_comp {f : Hom A B} {g : Hom B D} (hf : f.QuasiIso) (hg : g.QuasiIso) :
    (g.comp f).QuasiIso := by
  have e : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext fun ξ => Hom.mapH_comp g f ξ
  change Function.Bijective (g.comp f).mapH
  rw [e]
  exact hg.comp hf

theorem Hom.acyclic_of_quasiIso (f : Hom A B) (hf : f.QuasiIso) (hA : A.Acyclic) :
    B.Acyclic := fun ξ => by
  obtain ⟨η, rfl⟩ := hf.2 ξ
  rw [hA η, map_zero]

theorem Hom.acyclic_of_quasiIso' (f : Hom A B) (hf : f.QuasiIso) (hB : B.Acyclic) :
    A.Acyclic := fun _ => hf.1 ((hB _).trans (map_zero f.mapH).symm)

/-- A homogeneous cocycle of the target of a quasi-isomorphism is, up to a homogeneous
coboundary, the image of a homogeneous cocycle. -/
theorem Hom.exists_lift_of_quasiIso (f : Hom A B) (hf : f.QuasiIso) {h q : ℤ} {y : B.V}
    (hy : B.d y = 0) (hdeg : y ∈ B.deg h q) :
    ∃ (x : A.V) (w : B.V), A.d x = 0 ∧ x ∈ A.deg h q ∧ w ∈ B.deg (h - 1) q ∧
      B.d w = f.f x - y := by
  obtain ⟨ξ, hξ⟩ := hf.2 (B.cls y hy)
  have h1 : f.mapH (A.HProj (h, q) ξ) = B.cls y hy := by
    rw [f.mapH_HProj, hξ, HProj_cls]
    exact cls_congr _ _ _ (B.proj_of_mem (h, q) hdeg)
  obtain ⟨x, hx, hxdeg, hxe⟩ := A.exists_cls_of_mem_Hdeg (A.HProj_mem (h, q) ξ)
  rw [← hxe, Hom.mapH_cls] at h1
  simp only [cls, Submodule.Quotient.eq] at h1
  obtain ⟨t, ht⟩ : ∃ t, B.d t = f.f x - y := h1
  obtain ⟨w, hwdeg, hw⟩ :=
    B.exists_primitive_of_mem_deg (sub_mem (f.map_mem_deg hxdeg) hdeg) t ht
  exact ⟨x, w, hx, hxdeg, hwdeg, hw⟩

end GComplex

namespace DGCat

variable {k : Type} [Field k] {P : DGCat k} {ι : Type}

/-- The label `(μ, a, b)` of the shifted simple `Hom(L μ, -)⟨a, b⟩`. -/
abbrev ShiftLabel (ι : Type) : Type := ι × ℤ × ℤ

/-- The perverse degree `a + b` of a shifted simple. -/
abbrev ShiftLabel.deg (t : ShiftLabel ι) : ℤ := t.2.1 + t.2.2

/-- The label of the suspension: `S[1]` has label `(μ, a - 1, b)`. -/
abbrev ShiftLabel.susp (t : ShiftLabel ι) : ShiftLabel ι := (t.1, t.2.1 - 1, t.2.2)

theorem ShiftLabel.susp_injective : Function.Injective (ShiftLabel.susp (ι := ι)) := by
  rintro ⟨μ, a, b⟩ ⟨μ', a', b'⟩ h
  simp only [ShiftLabel.susp, Prod.mk.injEq] at h
  obtain ⟨rfl, h, rfl⟩ := h
  obtain rfl : a = a' := by omega
  rfl

theorem ShiftLabel.susp_ne (t : ShiftLabel ι) : t.susp ≠ t := by
  obtain ⟨μ, a, b⟩ := t
  intro h
  simp only [ShiftLabel.susp, Prod.mk.injEq] at h
  omega

variable (L : ι → P.Obj)

/-- The shifted simple `Hom(L μ, -)⟨a, b⟩` (X 4202–4204). -/
abbrev shiftedSimple (t : ShiftLabel ι) : P.LeftModule :=
  (P.yoneda (L t.1)).bishift t.2.1 t.2.2

/-- **A finite filtration by shifted simples** (X 4202–4203, 7574–7575), with the multiset of
its factors. The first factor is a submodule. When `sorted` is true the perverse degrees of
the factors do not decrease and are at least `e`; when it is false `e` plays no role. -/
inductive SimpleFiltration (sorted : Bool) :
    Multiset (ShiftLabel ι) → ℤ → P.LeftModule → Prop
  | zero {e : ℤ} {M : P.LeftModule} (h : ∀ c, (M.obj c).Acyclic) : SimpleFiltration sorted 0 e M
  | step {e : ℤ} {M : P.LeftModule} {l : Multiset (ShiftLabel ι)} (t : ShiftLabel ι)
      (ψ : (shiftedSimple L t).Hom M) (ht : sorted = true → t.deg = e)
      (hQ : SimpleFiltration sorted l e (LeftModule.cone ψ)) :
      SimpleFiltration sorted (t ::ₘ l) e M
  | mono {e e' : ℤ} {M : P.LeftModule} {l : Multiset (ShiftLabel ι)} (he : e ≤ e')
      (h : SimpleFiltration sorted l e' M) : SimpleFiltration sorted l e M

namespace SimpleFiltration

variable {L} {sorted : Bool} {l : Multiset (ShiftLabel ι)} {e : ℤ} {M M' : P.LeftModule}

/-- Filtrations are transported along objectwise quasi-isomorphisms. -/
theorem of_quasiIso (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (F : SimpleFiltration L sorted l e M) : SimpleFiltration L sorted l e M' := by
  induction F generalizing M' with
  | zero h => exact .zero fun c => (φ.app c).acyclic_of_quasiIso (hφ c) (h c)
  | step t ψ ht _ ih =>
    exact .step t (φ.comp ψ) ht
      (ih (LeftModule.conePush ψ φ) (LeftModule.conePush_quasiIso ψ φ hφ))
  | mono he _ ih => exact .mono he (ih φ hφ)

/-- Filtrations are transported back along objectwise quasi-isomorphisms. The submodule is
lifted up to a coboundary, and the two cones are compared by `LeftModule.coneHomotopy`. -/
theorem of_quasiIso' (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (F : SimpleFiltration L sorted l e M') : SimpleFiltration L sorted l e M := by
  induction F generalizing M with
  | zero h => exact .zero fun c => (φ.app c).acyclic_of_quasiIso' (hφ c) (h c)
  | step t ψ' ht _ ih =>
    obtain ⟨m, w, hm, hmdeg, hwdeg, hw⟩ := (φ.app (L t.1)).exists_lift_of_quasiIso (hφ _)
      ψ'.unitImage_closed ψ'.unitImage_mem
    let ψ : (shiftedSimple L t).Hom M := M.ofShiftedElement (L t.1) t.2.1 t.2.2 m hm hmdeg
    have hu : (φ.comp ψ).unitImage = (φ.app (L t.1)).f m := by
      change (φ.app (L t.1)).f (M.actL (L t.1) (L t.1) (P.id (L t.1)) m) = _
      rw [M.id_actL]
    let Θ := LeftModule.coneHomotopy (φ.comp ψ) ψ' (-w)
      (by rw [map_neg, hw, hu, neg_sub]) (neg_mem hwdeg)
    exact .step t ψ ht (ih (Θ.comp (LeftModule.conePush ψ φ)) fun c =>
      GComplex.Hom.quasiIso_comp (LeftModule.conePush_quasiIso ψ φ hφ c)
        (LeftModule.coneHomotopy_quasiIso _ _ _ _ _ c))
  | mono he _ ih => exact .mono he (ih φ hφ)

/-- A sorted filtration is empty, or starts with a factor of lowest degree. -/
theorem cases_sorted (F : SimpleFiltration L true l e M) :
    (l = 0 ∧ ∀ c, (M.obj c).Acyclic) ∨
      ∃ (t : ShiftLabel ι) (l₁ : Multiset (ShiftLabel ι)) (ψ : (shiftedSimple L t).Hom M),
        l = t ::ₘ l₁ ∧ e ≤ t.deg ∧ SimpleFiltration L true l₁ t.deg (LeftModule.cone ψ) := by
  induction F with
  | zero h => exact Or.inl ⟨rfl, h⟩
  | step t ψ ht hQ _ =>
    refine Or.inr ⟨t, _, ψ, rfl, (ht rfl).ge, ?_⟩
    rw [ht rfl]
    exact hQ
  | mono he _ ih =>
    rcases ih with h | ⟨t, l₁, ψ, hl, hle, hQ⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, l₁, ψ, hl, he.trans hle, hQ⟩

/-- The degrees of a sorted filtration are at least its bound. -/
theorem le_deg (F : SimpleFiltration L true l e M) : ∀ t ∈ l, e ≤ t.deg := by
  induction F with
  | zero _ => intro t ht; simp at ht
  | step t ψ ht _ ih =>
    intro t' ht'
    rcases Multiset.mem_cons.1 ht' with rfl | h
    · exact (ht rfl).ge
    · exact ih t' h
  | mono he _ ih => exact fun t ht => he.trans (ih t ht)

/-- The shifted simple of degree `e` has values on the simples in `δ ≥ e`
(Proposition X:7.2(2)). -/
theorem shiftedSimple_cohGE (S : P.SimpleLabels L) (t : ShiftLabel ι) (ν : ι) :
    ((shiftedSimple L t).obj (L ν)).CohGE t.deg := by
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  change (P.Hom (L t.1) (L ν)).Hdeg (h - t.2.1) (m - h - t.2.2) = ⊥
  have hd : t.deg = t.2.1 + t.2.2 := rfl
  exact (S.lower t.1 ν).Hdeg_eq_bot (by omega)

/-- A module with a sorted filtration of degrees at least `e` has its values on the simples
in `δ ≥ e`. -/
theorem cohGE (S : P.SimpleLabels L) (F : SimpleFiltration L true l e M) (ν : ι) :
    (M.obj (L ν)).CohGE e := by
  induction F with
  | zero h => exact (h _).cohGE _
  | step t ψ ht _ ih =>
    exact GComplex.CohGE.of_cone (ψ.app (L ν)) (ht rfl ▸ shiftedSimple_cohGE S t ν) ih
  | mono he _ ih => exact ih.mono he

/-- **Hom bounds against the simples bound the composition factors.** If the values of `M`
on the simples are in `δ ≥ n`, every factor of a sorted filtration of `M` has degree at
least `n`: the unit class of the first factor survives in `M`. -/
theorem forall_deg_ge (S : P.SimpleLabels L) (F : SimpleFiltration L true l e M) {n : ℤ}
    (hM : ∀ ν, (M.obj (L ν)).CohGE n) : ∀ t ∈ l, n ≤ t.deg := by
  induction F with
  | zero _ => intro t ht; simp at ht
  | @step e M l t ψ ht hQ _ =>
    rcases le_or_gt n e with hle | hlt
    · exact fun t' ht' => hle.trans ((SimpleFiltration.step t ψ ht hQ).le_deg t' ht')
    · exfalso
      have hid : (P.Hom (L t.1) (L t.1)).cls (P.id (L t.1)) (P.id_closed (L t.1)) ∈
          ((shiftedSimple L t).obj (L t.1)).Hdeg t.2.1 t.2.2 :=
        GComplex.cls_mem_Hdeg _ _ (P.id_mem_bishift (L t.1) t.2.1 t.2.2)
      have hz := (ψ.app (L t.1)).mapH_mem_Hdeg hid
      have hte : t.deg = e := ht rfl
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      rw [(hM t.1).Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
      exact S.id_ne_zero t.1 ((ψ.app (L t.1)).eq_zero_of_cone_Hdeg
        ((hQ.cohGE S t.1).Hdeg_eq_bot (by omega)) hid hz)
  | mono _ _ ih => exact ih hM

/-- **The exchange step** (X 4202–4203). If `S → M → Q` is a triangle with `S` the shifted
simple of label `t` and `Q` sorted with factors `l'`, then `M` is sorted, with factors `t` and
`l'`, or with the factors `l'` less one copy of the label of `S[1]`. -/
theorem insert (S : P.SimpleLabels L) (n : ℕ) :
    ∀ (l' : Multiset (ShiftLabel ι)), l'.card = n → ∀ (e : ℤ) (M : P.LeftModule)
      (t : ShiftLabel ι) (ψ : (shiftedSimple L t).Hom M),
      SimpleFiltration L true l' e (LeftModule.cone ψ) →
      ∃ l'', SimpleFiltration L true l'' (min t.deg e) M ∧
        (l'' = t ::ₘ l' ∨ l' = t.susp ::ₘ l'') := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l' hn e M t ψ F
  rcases F.cases_sorted with ⟨rfl, hac⟩ | ⟨t', l₁, ψ', rfl, he, F₁⟩
  · exact ⟨t ::ₘ 0, .mono (min_le_left _ _) (.step t ψ (fun _ => rfl) (.zero hac)), Or.inl rfl⟩
  rcases le_or_gt t.deg t'.deg with hle | hlt
  · exact ⟨t ::ₘ t' ::ₘ l₁, .mono (min_le_left _ _) (.step t ψ (fun _ => rfl)
      (.mono hle (.step t' ψ' (fun _ => rfl) F₁))), Or.inl rfl⟩
  obtain ⟨μ, a, b⟩ := t
  obtain ⟨μ', a', b'⟩ := t'
  have hlt' : a' + b' < a + b := hlt
  -- The image of the identity under `ψ' : S' → cone ψ`, with its two components.
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀ : (P.Hom (L μ) (L μ')).V,
      p₀ = (show (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V from ψ'.unitImage).1 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : (M.obj (L μ')).V,
      r₀ = (show (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V from ψ'.unitImage).2 := ⟨_, rfl⟩
  have hu : ψ'.unitImage = ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) := by
    rw [hp₀def, hr₀def]
    rfl
  have hcl : (GComplex.cone (ψ.app (L μ'))).d
      ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = 0 := by
    rw [← hu]
    exact ψ'.unitImage_closed
  have hdeg : ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) ∈
      (GComplex.cone (ψ.app (L μ'))).deg a' b' := by
    rw [← hu]
    exact ψ'.unitImage_mem
  rw [GComplex.cone_d_apply] at hcl
  have hp₀ : (P.Hom (L μ) (L μ')).d p₀ = 0 := neg_eq_zero.mp (congrArg Prod.fst hcl)
  have hr₀ : (ψ.app (L μ')).f p₀ + (M.obj (L μ')).d r₀ = 0 := congrArg Prod.snd hcl
  have hp₀deg : p₀ ∈ (P.Hom (L μ) (L μ')).deg (a' + 1 - a) (b' - b) := hdeg.1
  have hr₀deg : r₀ ∈ (M.obj (L μ')).deg a' b' := hdeg.2
  have hψ' : ∀ (c₀ : P.Obj) (y' : (P.Hom (L μ') c₀).V), (ψ'.app c₀).f y' =
      ((P.compL (L μ) (L μ') c₀ ((P.Hom (L μ') c₀).sgn y') p₀, M.actL (L μ') c₀ y' r₀) :
        (P.Hom (L μ) c₀).V × (M.obj c₀).V) := by
    intro c₀ y'
    exact (ψ'.app_shiftedYoneda c₀ y').trans
      ((congrArg ((LeftModule.cone ψ).actL (L μ') c₀ y') hu).trans
        (LeftModule.cone_actL' ψ (L μ') c₀ y' p₀ r₀))
  by_cases hz : (P.Hom (L μ) (L μ')).cls p₀ hp₀ = 0
  · -- The obstruction vanishes: `S'` lifts to a submodule of `M`.
    obtain ⟨w, hw⟩ := ((P.Hom (L μ) (L μ')).cls_eq_zero_iff_exists p₀ hp₀).1 hz
    obtain ⟨w₀, hw₀deg, hw₀⟩ := (P.Hom (L μ) (L μ')).exists_primitive_of_mem_deg hp₀deg w hw
    have hw₀deg' : w₀ ∈ (P.Hom (L μ) (L μ')).deg (a' - a) (b' - b) := by
      rw [show a' - a = a' + 1 - a - 1 by ring]
      exact hw₀deg
    have hψw : (M.obj (L μ')).d ((ψ.app (L μ')).f w₀) = (ψ.app (L μ')).f p₀ := by
      rw [← hw₀]
      exact ((ψ.app (L μ')).comm_apply w₀).symm
    have hm' : (M.obj (L μ')).d (r₀ + (ψ.app (L μ')).f w₀) = 0 := by
      rw [map_add, hψw, add_comm]
      exact hr₀
    have hm'deg : r₀ + (ψ.app (L μ')).f w₀ ∈ (M.obj (L μ')).deg a' b' :=
      add_mem hr₀deg ((ψ.app (L μ')).map_mem_deg
        (show w₀ ∈ (((P.yoneda (L μ)).bishift a b).obj (L μ')).deg a' b' from hw₀deg'))
    let ψ'' : (shiftedSimple L (μ', a', b')).Hom M :=
      M.ofShiftedElement (L μ') a' b' (r₀ + (ψ.app (L μ')).f w₀) hm' hm'deg
    have hu'' : ((LeftModule.coneIncl ψ).comp ψ'').unitImage =
        (((0 : (P.Hom (L μ) (L μ')).V), r₀ + (ψ.app (L μ')).f w₀) :
          (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) := by
      change (((0 : (P.Hom (L μ) (L μ')).V), M.actL (L μ') (L μ') (P.id (L μ'))
        (r₀ + (ψ.app (L μ')).f w₀)) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = _
      rw [M.id_actL]
    have hΘ : ((LeftModule.cone ψ).obj (L μ')).d
        ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) =
        ((LeftModule.coneIncl ψ).comp ψ'').unitImage - ψ'.unitImage := by
      rw [hu'', hu]
      change (GComplex.cone (ψ.app (L μ'))).d
        ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = _
      rw [GComplex.cone_d_apply, hw₀, map_zero, add_zero]
      exact Prod.ext (zero_sub p₀).symm (add_sub_cancel_left r₀ _).symm
    have hΘdeg : ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) ∈
        ((LeftModule.cone ψ).obj (L μ')).deg (a' - 1) b' := by
      refine ⟨?_, zero_mem _⟩
      change w₀ ∈ (P.Hom (L μ) (L μ')).deg (a' - 1 + 1 - a) (b' - b)
      rw [show a' - 1 + 1 - a = a' - a by ring]
      exact hw₀deg'
    have F₂ := (F₁.of_quasiIso
      (LeftModule.coneHomotopy ψ' ((LeftModule.coneIncl ψ).comp ψ'') _ hΘ hΘdeg)
      (LeftModule.coneHomotopy_quasiIso _ _ _ _ _)).of_quasiIso
        (LeftModule.coneSwap ψ ψ'') (LeftModule.coneSwap_quasiIso ψ ψ'')
    obtain ⟨l₁'', F₃, hl⟩ := ih (Multiset.card l₁) (by rw [← hn, Multiset.card_cons]; omega) l₁
      rfl _ (LeftModule.cone ψ'') (μ, a, b) ((LeftModule.coneIncl ψ'').comp ψ) F₂
    rw [min_eq_right hlt.le] at F₃
    refine ⟨(μ', a', b') ::ₘ l₁'', .mono ((min_le_right _ _).trans he)
      (.step (μ', a', b') ψ'' (fun _ => rfl) F₃), ?_⟩
    rcases hl with rfl | rfl
    · exact Or.inl (Multiset.cons_swap _ _ _)
    · exact Or.inr (Multiset.cons_swap _ _ _)
  · -- The obstruction is a nonzero multiple of an identity: `S'` is `S[1]` and cancels `S`.
    have hmem := (P.Hom (L μ) (L μ')).cls_mem_Hdeg hp₀ hp₀deg
    have hne : (P.Hom (L μ) (L μ')).Hdeg (a' + 1 - a) (b' - b) ≠ ⊥ := fun hb => hz (by
      rw [hb] at hmem
      exact (Submodule.mem_bot k).1 hmem)
    have hδ : a' + 1 - a + (b' - b) = 0 := by
      by_contra hne0
      exact hne ((S.lower μ μ').Hdeg_eq_bot (by omega))
    have hb : b' - b = 0 := by
      by_contra hq
      exact hne (S.boundary μ μ' _ _ hδ hq)
    have hμ : μ = μ' := by
      by_contra hμ
      rw [show a' + 1 - a = 0 by omega, hb] at hne
      exact hne (S.orthogonal μ μ' hμ)
    obtain rfl : b' = b := by omega
    obtain rfl : a' = a - 1 := by omega
    subst hμ
    rw [show a - 1 + 1 - a = 0 by ring, sub_self, S.scalar μ] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hz hc.symm
    have hcl2 : (P.Hom (L μ) (L μ)).d (p₀ - c • P.id (L μ)) = 0 := by
      rw [map_sub, map_smul, hp₀, P.id_closed, smul_zero, sub_zero]
    have hz2 : (P.Hom (L μ) (L μ)).cls (p₀ - c • P.id (L μ)) hcl2 = 0 := by
      have e : (P.Hom (L μ) (L μ)).cls (p₀ - c • P.id (L μ)) hcl2 =
          (P.Hom (L μ) (L μ)).cls p₀ hp₀ -
            c • (P.Hom (L μ) (L μ)).cls (P.id (L μ)) (P.id_closed (L μ)) := rfl
      rw [e, hc, sub_self]
    obtain ⟨w₁, hw₁⟩ := (GComplex.cls_eq_zero_iff_exists _ _ hcl2).1 hz2
    have hp₀' : p₀ = c • P.id (L μ) + (P.Hom (L μ) (L μ)).d w₁ := by
      rw [hw₁]
      abel
    have hfst : ∀ (c₀ : P.Obj) (y' : (P.Hom (L μ) c₀).V), (P.Hom (L μ) c₀).d y' = 0 →
        P.compL (L μ) (L μ) c₀ ((P.Hom (L μ) c₀).sgn y') p₀ =
          c • (P.Hom (L μ) c₀).sgn y' +
            (P.Hom (L μ) c₀).d (P.compL (L μ) (L μ) c₀ y' w₁) := by
      intro c₀ y' hy'
      rw [hp₀', map_add, map_smul, P.compL_id, P.d_compL, hy', map_zero,
        LinearMap.zero_apply, zero_add]
    have hqi : ∀ c₀,
        (((LeftModule.coneIncl ψ').comp (LeftModule.coneIncl ψ)).app c₀).QuasiIso := by
      intro c₀
      refine GComplex.coneIncl_coneIncl_quasiIso (ψ.app c₀) (ψ'.app c₀) ?_ ?_
      · intro (y' : (P.Hom (L μ) c₀).V) hy' ⟨(u : (P.Hom (L μ) c₀).V), hu₁⟩
        have e1 : (P.Hom (L μ) c₀).d u = c • (P.Hom (L μ) c₀).sgn y' +
            (P.Hom (L μ) c₀).d (P.compL (L μ) (L μ) c₀ y' w₁) :=
          hu₁.trans ((congrArg Prod.fst (hψ' c₀ y')).trans (hfst c₀ y' hy'))
        refine ⟨-(P.Hom (L μ) c₀).sgn (c⁻¹ • (u - P.compL (L μ) (L μ) c₀ y' w₁)), ?_⟩
        change (P.Hom (L μ) c₀).d
          (-(P.Hom (L μ) c₀).sgn (c⁻¹ • (u - P.compL (L μ) (L μ) c₀ y' w₁))) = y'
        rw [map_neg, GComplex.d_sgn, neg_neg, map_smul, map_sub, e1, add_sub_cancel_right,
          smul_smul, inv_mul_cancel₀ hc0, one_smul, GComplex.sgn_sgn]
      · intro (y : (P.Hom (L μ) c₀).V) hy
        have hv' : (P.Hom (L μ) c₀).d (c⁻¹ • (P.Hom (L μ) c₀).sgn y) = 0 := by
          rw [map_smul, GComplex.d_sgn, show (P.Hom (L μ) c₀).d y = 0 from hy, map_zero,
            neg_zero, smul_zero]
        have e2 := (congrArg Prod.fst (hψ' c₀ (c⁻¹ • (P.Hom (L μ) c₀).sgn y))).trans
          (hfst c₀ _ hv')
        refine ⟨c⁻¹ • (P.Hom (L μ) c₀).sgn y,
          -(P.compL (L μ) (L μ) c₀ (c⁻¹ • (P.Hom (L μ) c₀).sgn y) w₁), hv', ?_⟩
        refine Eq.trans ?_ (congrArg (· + (P.Hom (L μ) c₀).d
          (-(P.compL (L μ) (L μ) c₀ (c⁻¹ • (P.Hom (L μ) c₀).sgn y) w₁))) e2.symm)
        change y = c • (P.Hom (L μ) c₀).sgn (c⁻¹ • (P.Hom (L μ) c₀).sgn y) +
          (P.Hom (L μ) c₀).d (P.compL (L μ) (L μ) c₀ (c⁻¹ • (P.Hom (L μ) c₀).sgn y) w₁) +
          (P.Hom (L μ) c₀).d (-(P.compL (L μ) (L μ) c₀ (c⁻¹ • (P.Hom (L μ) c₀).sgn y) w₁))
        rw [map_neg, add_neg_cancel_right, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
          GComplex.sgn_sgn]
    exact ⟨l₁, .mono ((min_le_right _ _).trans he) (F₁.of_quasiIso' _ hqi), Or.inr rfl⟩

/-- **Finite perverse truncations** (X 4202–4203, 7574–7575), from Proposition X:7.2(2).
Every finite filtration by shifted simples can be sorted into nondecreasing perverse degree.
The factors of the sorted filtration are those of the given one, with some pairs `S`, `S[1]`
removed. -/
theorem sort (S : P.SimpleLabels L) (F : SimpleFiltration L false l e M) :
    ∃ (l' c : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' M ∧
      l = l' + c + c.map ShiftLabel.susp := by
  induction F with
  | zero h => exact ⟨0, 0, 0, .zero h, by simp⟩
  | step t ψ _ _ ih =>
    obtain ⟨l', c, e', F, rfl⟩ := ih
    obtain ⟨l'', F'', h | h⟩ := insert S _ l' rfl e' _ t ψ F
    · subst h
      exact ⟨_, c, _, F'', by simp only [Multiset.cons_add]⟩
    · subst h
      refine ⟨l'', t ::ₘ c, _, F'', ?_⟩
      simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
      abel
  | mono _ _ ih => exact ih

/-- The cone of a map from a shifted simple `S` to a filtered module is filtered, with the
extra factor `S[1]`. -/
theorem cone (F : SimpleFiltration L false l e M) :
    ∀ (t : ShiftLabel ι) (ψ₀ : (shiftedSimple L t).Hom M),
      SimpleFiltration L false (t.susp ::ₘ l) e (LeftModule.cone ψ₀) := by
  induction F with
  | @zero e M h =>
    intro t ψ₀
    obtain ⟨w, hw⟩ := (h (L t.1)).cycle_bounds ψ₀.unitImage ψ₀.unitImage_closed
    obtain ⟨w, hwdeg, hw⟩ := (M.obj (L t.1)).exists_primitive_of_mem_deg ψ₀.unitImage_mem w hw
    have hx₀ : ((LeftModule.cone ψ₀).obj (L t.1)).d
        ((P.id (L t.1), -w) : (P.Hom (L t.1) (L t.1)).V × (M.obj (L t.1)).V) = 0 := by
      change (GComplex.cone (ψ₀.app (L t.1))).d
        ((P.id (L t.1), -w) : (P.Hom (L t.1) (L t.1)).V × (M.obj (L t.1)).V) = 0
      rw [GComplex.cone_d_apply, map_neg, hw]
      refine Prod.ext ?_ (add_neg_cancel _)
      change -(P.Hom (L t.1) (L t.1)).d (P.id (L t.1)) = 0
      rw [P.id_closed, neg_zero]
    have hx₀deg : ((P.id (L t.1), -w) : (P.Hom (L t.1) (L t.1)).V × (M.obj (L t.1)).V) ∈
        ((LeftModule.cone ψ₀).obj (L t.1)).deg (t.2.1 - 1) t.2.2 := by
      refine ⟨?_, neg_mem hwdeg⟩
      change P.id (L t.1) ∈ (P.Hom (L t.1) (L t.1)).deg (t.2.1 - 1 + 1 - t.2.1) (t.2.2 - t.2.2)
      rw [show t.2.1 - 1 + 1 - t.2.1 = 0 by ring, sub_self]
      exact P.id_deg _
    let χ : (shiftedSimple L t.susp).Hom (LeftModule.cone ψ₀) :=
      (LeftModule.cone ψ₀).ofShiftedElement (L t.1) (t.2.1 - 1) t.2.2 _ hx₀ hx₀deg
    refine .step t.susp χ (fun hf => absurd hf Bool.false_ne_true)
      (.zero fun c => (χ.app c).acyclic_cone ?_)
    have hχ : ∀ f : (P.Hom (L t.1) c).V, (χ.app c).f f =
        (((P.Hom (L t.1) c).sgn f, -M.actL (L t.1) c f w) :
          (P.Hom (L t.1) c).V × (M.obj c).V) := by
      intro f
      change (LeftModule.cone ψ₀).actL (L t.1) c f
        ((P.id (L t.1), -w) : (P.Hom (L t.1) (L t.1)).V × (M.obj (L t.1)).V) = _
      rw [LeftModule.cone_actL']
      exact Prod.ext (P.compL_id _ _ _) (map_neg _ _)
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro ξ hξ
      obtain ⟨(f : (P.Hom (L t.1) c).V), hf, rfl⟩ := GComplex.exists_cls ξ
      rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
      obtain ⟨(yz : (P.Hom (L t.1) c).V × (M.obj c).V), hyz⟩ := hξ
      obtain ⟨y, z⟩ := yz
      have hyz' : (GComplex.cone (ψ₀.app c)).d ((y, z) : (P.Hom (L t.1) c).V × (M.obj c).V) =
          (((P.Hom (L t.1) c).sgn f, -M.actL (L t.1) c f w) :
            (P.Hom (L t.1) c).V × (M.obj c).V) := hyz.trans (hχ f)
      rw [GComplex.cone_d_apply] at hyz'
      have h1 : -(P.Hom (L t.1) c).d y = (P.Hom (L t.1) c).sgn f := congrArg Prod.fst hyz'
      refine (GComplex.cls_eq_zero_iff_exists _ _ hf).2 ⟨(P.Hom (L t.1) c).sgn y, ?_⟩
      change (P.Hom (L t.1) c).d ((P.Hom (L t.1) c).sgn y) = f
      rw [GComplex.d_sgn, ← map_neg, h1, GComplex.sgn_sgn]
    · intro ξ
      obtain ⟨(yz : (P.Hom (L t.1) c).V × (M.obj c).V), hc, rfl⟩ := GComplex.exists_cls ξ
      obtain ⟨y, z⟩ := yz
      have hc' : (GComplex.cone (ψ₀.app c)).d ((y, z) : (P.Hom (L t.1) c).V × (M.obj c).V) =
        0 := hc
      rw [GComplex.cone_d_apply] at hc'
      have hy : (P.Hom (L t.1) c).d y = 0 := neg_eq_zero.mp (congrArg Prod.fst hc')
      have hz : (ψ₀.app c).f y + (M.obj c).d z = 0 := congrArg Prod.snd hc'
      have hsy : (P.Hom (L t.1) c).d ((P.Hom (L t.1) c).sgn y) = 0 := by
        rw [GComplex.d_sgn, hy, map_zero, neg_zero]
      have hz' : (M.obj c).d (z + M.actL (L t.1) c ((P.Hom (L t.1) c).sgn y) w) = 0 := by
        rw [map_add, M.d_actL, hsy, map_zero, LinearMap.zero_apply, zero_add, GComplex.sgn_sgn,
          hw, ← ψ₀.app_shiftedYoneda, add_comm]
        exact hz
      obtain ⟨v, hv⟩ := (h c).cycle_bounds _ hz'
      refine ⟨GComplex.cls _ ((P.Hom (L t.1) c).sgn y) hsy, ?_⟩
      rw [GComplex.Hom.mapH_cls]
      refine GComplex.cls_eq_of_sub_eq_d _ _ hc
        ((0, -v) : (P.Hom (L t.1) c).V × (M.obj c).V) ?_
      refine Eq.trans (GComplex.cone_d_apply (ψ₀.app c) 0 (-v)) ?_
      refine Eq.trans ?_ (congrArg (· - ((y, z) : (P.Hom (L t.1) c).V × (M.obj c).V))
        (hχ ((P.Hom (L t.1) c).sgn y)).symm)
      change _ = (((P.Hom (L t.1) c).sgn ((P.Hom (L t.1) c).sgn y),
        -M.actL (L t.1) c ((P.Hom (L t.1) c).sgn y) w) : (P.Hom (L t.1) c).V × (M.obj c).V) -
          (y, z)
      rw [GComplex.sgn_sgn, map_zero, map_zero, neg_zero, zero_add, map_neg, hv,
        Prod.mk_sub_mk, sub_self]
      refine Prod.ext rfl ?_
      change -(z + M.actL (L t.1) c ((P.Hom (L t.1) c).sgn y) w) =
        -M.actL (L t.1) c ((P.Hom (L t.1) c).sgn y) w - z
      abel
  | step t₁ ψ₁ _ _ ih =>
    intro t ψ₀
    have h := (ih t ((LeftModule.coneIncl ψ₁).comp ψ₀)).of_quasiIso'
      (LeftModule.coneSwap ψ₀ ψ₁) (LeftModule.coneSwap_quasiIso ψ₀ ψ₁)
    rw [Multiset.cons_swap]
    exact .step t₁ ((LeftModule.coneIncl ψ₀).comp ψ₁) (fun hf => absurd hf Bool.false_ne_true) h
  | mono he _ ih => exact fun t ψ₀ => .mono he (ih t ψ₀)

/-- **The factors of the cone of Lemma X:11.4** (X 6983–6984). Let `U` be filtered by `S[1]`
and the factors `l` of a module `W`, where the label `t` of `S` occurs exactly once in `l` and
the label of `S[2]` does not occur. If the values of `U` on the simples are in `δ ≥ deg S`,
then `U` has a sorted filtration whose factors are factors of `W` other than `S`. -/
theorem sort_of_cohGE [DecidableEq ι] (S : P.SimpleLabels L) {U : P.LeftModule}
    {t : ShiftLabel ι} (F : SimpleFiltration L false (t.susp ::ₘ l) e U)
    (hU : ∀ ν, (U.obj (L ν)).CohGE t.deg) (hcount : l.count t = 1) (h2 : t.susp.susp ∉ l) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' U ∧
      ∀ x ∈ l', x ∈ l ∧ x ≠ t := by
  obtain ⟨l', c, e', F', hl⟩ := F.sort S
  have hdeg := F'.forall_deg_ge S hU
  have hE : ∀ x, Multiset.count x (t.susp ::ₘ l) = Multiset.count x l' + Multiset.count x c +
      Multiset.count x (c.map ShiftLabel.susp) := fun x => by
    rw [hl, Multiset.count_add, Multiset.count_add]
  have hmap : ∀ x : ShiftLabel ι,
      Multiset.count x.susp (c.map ShiftLabel.susp) = Multiset.count x c := fun x =>
    Multiset.count_map_eq_count' _ _ ShiftLabel.susp_injective x
  have hsd : t.susp.deg = t.deg - 1 := by
    change t.2.1 - 1 + t.2.2 = t.2.1 + t.2.2 - 1
    ring
  have h0 : Multiset.count t.susp l' = 0 := Multiset.count_eq_zero.2 fun hmem => by
    have := hdeg _ hmem
    omega
  have e1 := hE t.susp
  rw [Multiset.count_cons_self, h0, hmap, zero_add] at e1
  have e2 := hE t.susp.susp
  rw [Multiset.count_cons_of_ne t.susp.susp_ne, Multiset.count_eq_zero.2 h2, hmap] at e2
  have e3 := hE t
  rw [Multiset.count_cons_of_ne t.susp_ne.symm, hcount] at e3
  have ht : Multiset.count t l' = 0 := by omega
  refine ⟨l', e', F', fun x hx => ⟨?_, fun hxt => ?_⟩⟩
  · have hx' : x ∈ t.susp ::ₘ l := by
      rw [hl]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))
    rcases Multiset.mem_cons.1 hx' with rfl | h
    · have := hdeg _ hx
      omega
    · exact h
  · subst hxt
    exact Multiset.count_eq_zero.1 ht hx

/-- **The composition series of the cone of Lemma X:11.4** (X 6983–6984), from a filtration
of the stack. Let `u : X → L ν` be a closed map of bidegree `(0, 0)` and let the module of `X`
have a finite filtration by shifted simples in which `L ν`, unshifted, occurs once and every
other factor is a shift of a different simple. If the fiber of `u` has maps from the simples
in `δ ≥ 0`, it has a sorted filtration whose factors are among the other factors. -/
theorem cone_ofElement (S : P.SimpleLabels L) {X : P.Obj} {ν : ι} (u : (P.Hom X (L ν)).V)
    (hu : (P.Hom X (L ν)).d u = 0) (hdeg : u ∈ (P.Hom X (L ν)).deg 0 0)
    (F : SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e (P.yoneda X)) (hl : ∀ x ∈ l, x.1 ≠ ν)
    (hn : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)).obj (L μ)).CohGE 0) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' (LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)) ∧
        ∀ x ∈ l', x ∈ l := by
  classical
  let ψ₀ : (shiftedSimple L (ν, 0, 0)).Hom (P.yoneda X) :=
    (P.yoneda X).ofShiftedElement (L ν) 0 0 u hu hdeg
  have hnot : ((ν, 0, 0) : ShiftLabel ι) ∉ l := fun h => hl _ h rfl
  obtain ⟨l', e', F', hmem⟩ := ((F.cone (ν, 0, 0) ψ₀).of_quasiIso
    ((P.yoneda X).coneUnshiftZero (L ν) u hu hdeg)
    ((P.yoneda X).coneUnshiftZero_quasiIso (L ν) u hu hdeg)).sort_of_cohGE S
    (t := (ν, 0, 0)) (fun μ => (hn μ).mono (by simp [ShiftLabel.deg]))
    (by rw [Multiset.count_cons_self, Multiset.count_eq_zero.2 hnot])
    (fun h => by
      rcases Multiset.mem_cons.1 h with h | h
      · simp [ShiftLabel.susp] at h
      · exact hl _ h rfl)
  refine ⟨l', e', F', fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hmem x hx
  exact (Multiset.mem_cons.1 h1).resolve_left h2

/-- The factors of a sorted filtration obtained from an unsorted one are among its factors. -/
theorem exists_sorted (S : P.SimpleLabels L) (F : SimpleFiltration L false l e M) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' M ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨l', c, e', F', rfl⟩ := F.sort S
  exact ⟨l', e', F', fun x hx => Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))⟩

/-- A sorted filtration by shifted simples is a `SortedFiltration`. -/
theorem sortedFiltration {fac : ℤ → P.LeftModule → Prop} (F : SimpleFiltration L true l e M)
    (hfac : ∀ x ∈ l, fac x.deg (shiftedSimple L x)) : SortedFiltration fac e M := by
  induction F with
  | zero h => exact .zero h
  | step t ψ ht _ ih =>
    exact .step ψ (ht rfl ▸ hfac t (Multiset.mem_cons_self t _))
      (ih fun x hx => hfac x (Multiset.mem_cons_of_mem hx))
  | mono he _ ih => exact .mono he (ih hfac)

end SimpleFiltration

end DGCat

end ExoticS4
